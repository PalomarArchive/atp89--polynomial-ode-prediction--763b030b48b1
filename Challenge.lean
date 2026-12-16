module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Predicting one coordinate of an unknown polynomial flow

The ambient dimension is m+2 and the invariant dimension cap is l+2.
All components have total degree at most d. The field has no common coefficient
bound. A solution starts at zero and exists through H. The objective is its
second coordinate at time T to absolute error ε. Only query replies are
visible to a decision tree. A reply is a vector of exact real numbers.

The first result concerns field evaluations. The second allows any common
scalar linear functional on the space of polynomials, applied to each
component. Both results bound worst-case deterministic adaptive query counts.
-/

@[expose] public section

namespace FlowCost

variable {I Q Y Z S D K : Type}

/-- The surviving inputs A admit a common valid answer. -/
def Done (ok : I → Z → Prop) (A : I → Prop) : Prop :=
  ∃ z, ∀ i, A i → ok i z

/-- A deterministic decision tree with at most k queries can solve the
problem restricted to A. An empty branch may stop with any answer. -/
def Can (readout : I → Q → Y) (ok : I → Z → Prop) :
    Nat → (I → Prop) → Prop
  | 0, A => Done ok A
  | k+1, A => Done ok A ∨ ∃ q, ∀ y, Can readout ok k (fun i => A i ∧ readout i q = y)

end FlowCost

noncomputable section
namespace Physical
open FlowCost Set
variable {l m d : ℕ} {T H : ℝ} {Q : Type}

abbrev Point (l : ℕ) := ℝ × ℝ × (Fin l → ℝ)

def Solves (T : ℝ) (F : Point l → Point l) (f : ℝ → Point l) :=
  f 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt f (F (f t)) t

/-- Total degree at most d by the usual polynomial formation rules. The
    coordinates are x, y and l extra real coordinates. -/
inductive Poly (l : ℕ) : ℕ → (Point l → ℝ) → Prop where
  | const (d : ℕ) (b : ℝ) : Poly l d (fun _ => b)
  | x : Poly l 1 (fun s => s.1)
  | y : Poly l 1 (fun s => s.2.1)
  | z (i : Fin l) : Poly l 1 (fun s => s.2.2 i)
  | mono {d e f} : Poly l d f → d ≤ e → Poly l e f
  | plus {d f g} : Poly l d f → Poly l d g → Poly l d (fun s => f s + g s)
  | minus {d f g} : Poly l d f → Poly l d g → Poly l d (fun s => f s - g s)
  | scale {d f} (b : ℝ) : Poly l d f → Poly l d (fun s => b * f s)
  | times {d e f g} : Poly l d f → Poly l e g → Poly l (d+e) (fun s => f s * g s)
  | power {d f} (j : ℕ) : Poly l d f → Poly l (d*j) (fun s => (f s)^j)
  | sum {ι : Type} [Fintype ι] {d : ℕ} {f : ι → Point l → ℝ} :
      (∀ i, Poly l d (f i)) → Poly l d (fun s => ∑ i, f i s)
  | prod {d : Fin l → ℕ} {f : Fin l → Point l → ℝ} :
      (∀ i, Poly l (d i) (f i)) → Poly l (∑ i, d i) (fun s => ∏ i, f i s)

def PolynomialField (d : ℕ) (F : Point l → Point l) :=
  Poly l d (fun s => (F s).1) ∧ Poly l d (fun s => (F s).2.1) ∧
  ∀ i, Poly l d (fun s => (F s).2.2 i)

/-- All polynomial vector fields of the indicated total degree on l+2
    coordinates with a solution from zero through H. Only the field
    is exposed to a query. -/
structure Problem (l d : ℕ) (H : ℝ) where
  F : Point l → Point l
  deg : PolynomialField d F
  f : ℝ → Point l
  sol : Solves H F f

/-- The promised subspace is the range of some linear map from l+2
    coordinates. The map need not be injective. It is not a query reply. -/
def Invariant (l : ℕ) (F : Point m → Point m) : Prop :=
  ∃ E : Point l →ₗ[ℝ] Point m, ∀ x, ∃ y, F (E x) = E y

/-- Any adaptive point-evaluation strategy succeeding on all promised
    inputs needs at least the number of degree-at-most-d monomials in l+2 variables. -/
theorem invariant_point_lower (le : l ≤ m) (hd : 3 ≤ d) (ht : 0 < T) (th : T ≤ H)
    {ε : ℝ} (he : 0 ≤ ε) {n : ℕ}
    (alg : Can (fun (i : Problem m d H) => i.F) (fun i z => |(i.f T).2.1 - z| ≤ ε) n
      (fun i => Invariant l i.F)) : Nat.choose ((l+2)+d) d ≤ n := by
  sorry


/-- The vector space of scalar polynomials of total degree at most d,
    viewed as functions of m+2 variables. -/
def polys (m d : ℕ) : Submodule ℝ (Point m → ℝ) where
  carrier := {f | Poly m d f}
  zero_mem' := Poly.const _ 0
  add_mem' := fun hf hg => Poly.plus hf hg
  smul_mem' := fun c _ hf => Poly.scale c hf

def test (L : Q → (polys m d) →ₗ[ℝ] ℝ) (i : Problem m d H) (q : Q) : Point m :=
  (L q ⟨fun u => (i.F u).1, i.deg.1⟩,
   L q ⟨fun u => (i.F u).2.1, i.deg.2.1⟩,
   fun j => L q ⟨fun u => (i.F u).2.2 j, i.deg.2.2 j⟩)

/-- One common functional defined only on polynomials is applied to
    every component. T is the observation time and H the existence horizon. -/
theorem invariant_polynomial_lower (le : l ≤ m) (hd : 3 ≤ d) (ht : 0 < T) (th : T ≤ H)
    (L : Q → (polys m d) →ₗ[ℝ] ℝ) {ε : ℝ} (he : 0 ≤ ε) {n : ℕ}
    (alg : Can (test L) (fun (i : Problem m d H) z => |(i.f T).2.1 - z| ≤ ε) n
      (fun i => Invariant l i.F)) : Nat.choose ((l+2)+d) d ≤ n := by
  sorry

end Physical
