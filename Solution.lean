module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-! ## FlowCost -/
section
namespace FlowCost

variable {I Q Y Z S D K : Type}

/-- The surviving inputs A admit a common valid answer. -/
def Done (ok : I → Z → Prop) (A : I → Prop) : Prop :=
  ∃ z, ∀ i, A i → ok i z

/-- Inputs with exactly the specified replies on a batch of queries. -/
def Fiber (readout : I → Q → Y) (qs : List Q) (ys : List Y) (i : I) : Prop :=
  qs.map (readout i) = ys

/-- A deterministic decision tree with at most k queries can solve the
problem restricted to A. An empty branch may stop with any answer. -/
def Can (readout : I → Q → Y) (ok : I → Z → Prop) :
    Nat → (I → Prop) → Prop
  | 0, A => Done ok A
  | k+1, A => Done ok A ∨ ∃ q, ∀ y, Can readout ok k (fun i => A i ∧ readout i q = y)

/-- An elementary elimination structure for scalar tests on directions.
Over a field, update a x y is x minus a times y, both on scalar
coordinates and on direction vectors. Only elimination of one pivot
and preservation of a zero second argument are needed. The first m
coordinates separate the first m basis vectors diagonally. -/
def Frame (ev : Q → D → K) (coord : Nat → D → K) (basis : Nat → D)
    (zero : K) (update : K → K → K → K) (mix : K → D → D → D) (m : Nat) : Prop :=
  (∀ x, ∀ y, y ≠ zero → ∃ a, update a x y = zero) ∧
  (∀ a x, update a x zero = x) ∧
  (∀ q a u v, ev q (mix a u v) = update a (ev q u) (ev q v)) ∧
  (∀ j a u v, coord j (mix a u v) = update a (coord j u) (coord j v)) ∧
  (∀ j, j < m → coord j (basis j) ≠ zero) ∧
  (∀ i j, i < m → j < m → i ≠ j → coord i (basis j) = zero)

/-- For direction h an alternative gives the same answer to every
query annihilating h, but no output works for both inputs. -/
def Separates (readout : I → Q → Y) (ok : I → Z → Prop)
    (ev : Q → D → K) (zero : K) (i : I) (h : D) : Prop :=
  ∃ j, (∀ q, ev q h = zero → readout i q = readout j q) ∧
    ∀ z, ok i z → ¬ ok j z

/- One query can eliminate at most one pivot. Preserve the vanishing
   tests from earlier steps in the predicate P. The coordinate tests
   need only be diagonal on the chosen directions. -/
private theorem kernelAux
    (ev : Q → D → K) (zero : K)
    (update : K → K → K → K) (mix : K → D → D → D)
    (qs : List Q) (m : Nat) (coord : Nat → D → K) (basis : Nat → D)
    (fr : Frame ev coord basis zero update mix m)
    (P : D → Prop)
    (closed : ∀ a u v, P u → P v → P (mix a u v))
    (safe : ∀ i, i < m → P (basis i)) (small : qs.length < m) :
    ∃ h, P h ∧ (∀ q ∈ qs, ev q h = zero) ∧ ∃ j, coord j h ≠ zero := by
  induction qs generalizing m coord basis P with
  | nil =>
    have pos : 0 < m := small
    exact ⟨basis 0, safe 0 pos, by simp, 0, fr.2.2.2.2.1 0 pos⟩
  | cons q qs ih =>
    classical
    obtain ⟨kill, sub0, evMix, cMix, diag, off⟩ := fr
    let P' := fun u => P u ∧ ev q u = zero
    have cl' : ∀ a u v, P' u → P' v → P' (mix a u v) := by
      intro a u v hu hv
      refine ⟨closed a u v hu.1 hv.1, ?_⟩
      rw [evMix, hv.2, sub0, hu.2]
    have tail : qs.length < m - 1 := by simp at small; omega
    by_cases pivot : ∃ i, i < m ∧ ev q (basis i) ≠ zero
    · obtain ⟨p,hp,hn⟩ := pivot
      let skip := fun j : Nat => if j < p then j else j+1
      have idx : ∀ j, j < m - 1 → skip j < m := by
        intro j hj; unfold skip; split <;> omega
      have ne : ∀ j, skip j ≠ p := by
        intro j; unfold skip; split <;> omega
      have inj : ∀ i j, i ≠ j → skip i ≠ skip j := by
        intro i j h; unfold skip; split <;> split <;> omega
      have coeff : ∀ j, ∃ a, update a (ev q (basis (skip j))) (ev q (basis p)) = zero :=
        fun j => kill _ _ hn
      let a := fun j => Classical.choose (coeff j)
      let b := fun j => mix (a j) (basis (skip j)) (basis p)
      have good : ∀ j, j < m-1 → P' (b j) := by
        intro j hj
        refine ⟨closed _ _ _ (safe _ (idx j hj)) (safe _ hp), ?_⟩
        unfold b
        rw [evMix]
        exact Classical.choose_spec (coeff j)
      have same : ∀ i j, i < m-1 → coord (skip i) (b j) =
          coord (skip i) (basis (skip j)) := by
        intro i j hi
        unfold b
        rw [cMix, off _ _ (idx i hi) hp (ne i), sub0]
      have fr' : Frame ev (fun j => coord (skip j)) b zero update mix (m-1) := by
        refine ⟨kill, sub0, evMix, fun j => cMix (skip j), ?_, ?_⟩
        · intro i hi
          change coord (skip i) (b i) ≠ zero
          rw [same i i hi]; exact diag _ (idx i hi)
        · intro i j hi hj hij
          change coord (skip i) (b j) = zero
          rw [same i j hi]
          exact off _ _ (idx i hi) (idx j hj) (inj i j hij)
      obtain ⟨h,hh,ht,j,hj⟩ := ih _ _ _ fr' P' cl' good tail
      exact ⟨h, hh.1, List.forall_mem_cons.mpr ⟨hh.2,ht⟩, skip j, hj⟩
    · have good : ∀ j, j < m → P' (basis j) := by
        intro j hj
        refine ⟨safe j hj, ?_⟩
        apply Classical.byContradiction
        exact fun h => pivot ⟨j,hj,h⟩
      obtain ⟨h,hh,ht,hne⟩ := ih m coord basis
        ⟨kill,sub0,evMix,cMix,diag,off⟩ P' cl' good (by omega)
      exact ⟨h,hh.1,List.forall_mem_cons.mpr ⟨hh.2,ht⟩,hne⟩

private theorem kernel {ev : Q → D → K} {coord : Nat → D → K}
    {basis : Nat → D} {zero : K} {update : K → K → K → K}
    {mix : K → D → D → D} {m : Nat}
    (fr : Frame ev coord basis zero update mix m)
    (qs : List Q) (hs : qs.length < m) :
    ∃ h, (∀ q ∈ qs, ev q h = zero) ∧ ∃ j, coord j h ≠ zero := by
  obtain ⟨h,_,ht,hne⟩ := kernelAux ev zero update mix qs m coord basis fr
    (fun _ => True) (by intros; trivial) (by intros; trivial) hs
  exact ⟨h,ht,hne⟩

/- Any successful adaptive tree induces a single fixed query path on
   the chosen base, with one answer valid on that entire transcript. -/
private theorem path {readout : I → Q → Y} {ok : I → Z → Prop} {k : Nat}
    {A : I → Prop} (success : Can readout ok k A) (base : I) :
    ∃ qs : List Q, qs.length ≤ k ∧ ∃ z, ∀ j, A j →
        (∀ q ∈ qs, readout base q = readout j q) → ok j z := by
  induction k generalizing A with
  | zero =>
    rw [Can] at success
    obtain ⟨z,hz⟩ := success
    exact ⟨[], Nat.le_refl _, z, fun j hj _ => hz j hj⟩
  | succ k ih =>
    rw [Can] at success
    rcases success with ⟨z,hz⟩ | ⟨q,hq⟩
    · exact ⟨[], Nat.zero_le _, z, fun j hj _ => hz j hj⟩
    obtain ⟨qs,hl,z,hz⟩ := ih (hq (readout base q))
    refine ⟨q::qs, Nat.succ_le_succ hl, z, ?_⟩
    intro j hj he
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp he
    exact hz j ⟨hj,head.symm⟩ tail

/-- The lower-bound direction alone. -/
theorem adaptive_lower
    (readout : I → Q → Y) (ok : I → Z → Prop)
    (ev : Q → D → K) (coord : Nat → D → K) (basis : Nat → D)
    (zero : K) (update : K → K → K → K) (mix : K → D → D → D) (m k : Nat)
    (frame : Frame ev coord basis zero update mix m)
    (sep : ∃ i, ∀ h, (∃ j, coord j h ≠ zero) → Separates readout ok ev zero i h) :
    Can readout ok k (fun _ => True) → m ≤ k := by
  intro alg
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨i,hi⟩ := sep
  obtain ⟨qs,hl,z,hz⟩ := path alg i
  obtain ⟨h,he,hn⟩ := kernel frame qs (Nat.lt_of_le_of_lt hl small)
  obtain ⟨j,hj,fail⟩ := hi h hn
  exact fail z (hz i trivial (by intros; rfl))
    (hz j trivial (fun q hq => hj q (he q hq)))

end FlowCost
end

/-! ## Energy -/
section
open Filter Set Topology
/- Private ODE project. A primitive starting at zero and the local
   sign information used for the normalized variational equation. -/
noncomputable section
namespace Endpoint

def prim (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, f x

lemma prim_zero (f : ℝ → ℝ) : prim f 0 = 0 := by simp [prim]

lemma prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t :=
  (hf.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma prim_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr fun t => (prim_deriv hf t).continuousAt

lemma slope_bound {F G : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt F (G t) t)
    (hk : ∀ t ∈ Ioo a b, k ≤ G t) :
    k * (b-a) ≤ F b - F a := by
  rcases hab.eq_or_lt with h | h
  · subst b; simp
  have hc : ContinuousOn F (Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope F G h hc
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact (le_div_iff₀ (sub_pos.mpr h)).mp (eq ▸ hk t ht : k ≤ (F b - F a) / (b - a))

lemma signed {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (nz : ¬ ∀ᶠ t in 𝓝 (0:ℝ), f t = 0) :
    ∃ s : ℝ, s^2 = 1 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s * f t := by
  obtain ⟨n,g,hg,ne,eq⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr nz
  rcases lt_or_gt_of_ne ne with h | h
  · refine ⟨-1, by norm_num, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eq.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds] with t ht he hn
    rw [he, smul_eq_mul, sub_zero, neg_one_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos ht _) hn)
  · refine ⟨1, by norm_num, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eq.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds] with t ht he hn
    rw [he, smul_eq_mul, sub_zero, one_mul]
    exact mul_pos (pow_pos ht _) hn

lemma weak_signed {b : ℝ → ℝ} (hb : AnalyticAt ℝ b 0) :
    ∃ s : ℝ, s^2 = 1 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ s * b t := by
  by_cases z : ∀ᶠ t in 𝓝 (0:ℝ), b t = 0
  · refine ⟨1, by norm_num, ?_⟩
    filter_upwards [z.filter_mono nhdsWithin_le_nhds] with t ht
    simp [ht]
  obtain ⟨s,hs,h⟩ := signed hb z
  exact ⟨s,hs,h.mono fun _ ht => ht.le⟩

/-- The normalized velocity in the limiting equation. Here f = g/D + t b. -/
def Evolves (f b v : ℝ → ℝ) (w T : ℝ) : Prop :=
  Continuous v ∧ v 0 = 0 ∧ ∀ t ∈ Icc 0 T,
    HasDerivAt v (1 + w * (f t + b t * (v t - t))) t

lemma gain {f b v : ℝ → ℝ} {w T p s r u : ℝ}
    (hb : Continuous b) (hf : Continuous f) (hv : Evolves f b v w T)
    (hw : w = p*r) (hp : p^2 = 1) (hr : 0 < r)
    (hs : ∀ t ∈ Ioo 0 u, 0 < s*f t ∧ 0 ≤ p*b t)
    (hu : u ≤ T) (t : ℝ) (ht : t ∈ Icc 0 u) :
    r * prim (fun x => s*f x) t ≤ s*p*(v t - t) := by
  let H := fun x => s*p*(v x - x)
  let A := fun x => Real.exp (-w * prim b x)
  have incl : ∀ x ∈ Icc 0 u, x ∈ Icc 0 T := fun _ hx => ⟨hx.1,hx.2.trans hu⟩
  have H0 : H 0 = 0 := by simp [H,hv.2.1]
  have Hd : ∀ x ∈ Icc 0 u, HasDerivAt H (r*(s*f x) + w*b x*H x) x := by
    intro x hx
    have d := ((hv.2.2 x (incl x hx)).sub (hasDerivAt_id' x)).const_mul (s*p)
    convert d using 1
    dsimp [H]
    rw [hw]
    linear_combination -s*r*f x*hp
  have pos : ∀ y ∈ Icc 0 u, 0 ≤ H y := by
    intro y hy
    have d : ∀ x ∈ Icc 0 y, HasDerivAt (fun z => A z * H z) (A x * (r*(s*f x))) x := by
      intro x hx
      have da : HasDerivAt A (A x * (-w * b x)) x :=
        ((prim_deriv hb x).const_mul (-w)).exp
      convert da.mul (Hd x ⟨hx.1,hx.2.trans hy.2⟩) using 1
      ring
    have est := slope_bound (G := fun x => A x * (r*(s*f x))) (k := 0) hy.1 d
      (fun x hx => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg hr.le (hs x ⟨hx.1,hx.2.trans_le hy.2⟩).1.le))
    simp only [H0, mul_zero, sub_zero, zero_mul] at est
    exact nonneg_of_mul_nonneg_right est (Real.exp_pos _)
  have d : ∀ x ∈ Icc 0 t, HasDerivAt
      (fun z => H z - r * prim (fun i => s*f i) z) (r*(p*b x)*H x) x := by
    intro x hx
    have dF := (prim_deriv (continuous_const.mul hf : Continuous (fun i => s*f i)) x).const_mul r
    convert (Hd x ⟨hx.1,hx.2.trans ht.2⟩).sub dF using 1
    simp only [hw,Pi.mul_apply]; ring
  have est := slope_bound (G := fun x => r*(p*b x)*H x) (k := 0) ht.1 d
    (fun x hx => mul_nonneg (mul_nonneg hr.le (hs x ⟨hx.1,hx.2.trans_le ht.2⟩).2)
      (pos x ⟨hx.1.le,hx.2.le.trans ht.2⟩))
  simp only [H0,prim_zero,mul_zero,sub_zero,zero_mul] at est
  exact sub_nonneg.mp est

lemma prim_mono {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, 0 ≤ f t) : prim f a ≤ prim f b := by
  have H := slope_bound hab (fun t _ => prim_deriv hf t) h
  rw [zero_mul] at H
  exact sub_nonneg.mp H

lemma prim_pos {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : 0 < a)
    (h : ∀ t ∈ Ioo 0 a, 0 < f t) : 0 < prim f a := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (prim f) f ha
    (prim_cont hf).continuousOn (fun t _ => prim_deriv hf t)
  have he' := h x hx
  rw [he,prim_zero,sub_zero,sub_zero] at he'
  simpa using (lt_div_iff₀ ha).mp he'

def energy (D v : ℝ → ℝ) (T : ℝ) := prim (fun t => D t * (v t)^2) T

lemma energy_lower {D v : ℝ → ℝ} (hD : Continuous D) (hv : Continuous v)
    {T a u L : ℝ} (hpos : ∀ t ∈ Icc 0 T, 0 < D t)
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u ≤ T)
    (hl : ∀ t ∈ Ioo a u, L ≤ D t * v t ^ 2) :
    L * (u-a) ≤ energy D v T := by
  have hc : Continuous (fun t => D t * v t ^ 2) := hD.mul (hv.pow 2)
  have h := slope_bound hau (fun t _ => prim_deriv hc t) hl
  have h1 := prim_mono hc ha (fun t ht =>
    mul_nonneg (hpos t ⟨ht.1.le,ht.2.le.trans (hau.trans hu)⟩).le (sq_nonneg _))
  have h2 := prim_mono hc hu (fun t ht =>
    mul_nonneg (hpos t ⟨(ha.trans hau).trans ht.1.le,ht.2.le⟩).le (sq_nonneg _))
  rw [prim_zero] at h1
  exact h.trans ((sub_le_self _ h1).trans h2)

/-- The weighted limiting energy is unbounded on the real parameter line.
Neither analytic dependence on w nor the identity theorem in w is needed. -/
theorem unbounded {D f b : ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hD : Continuous D) (hpos : ∀ t ∈ Icc 0 T, 0 < D t)
    (hf : Continuous f) (hb : Continuous b)
    (af : AnalyticAt ℝ f 0) (ab : AnalyticAt ℝ b 0)
    (trace : ¬ ∀ᶠ t in 𝓝 (0:ℝ), f t = 0)
    (flow : ∀ w, Evolves f b (v w) w T)
    (M : ℝ) : ∃ w, M < energy D (v w) T := by
  obtain ⟨s,hs,hf'⟩ := signed af trace
  obtain ⟨p,hp,hb'⟩ := weak_signed ab
  obtain ⟨z,hz,hz'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf'.and hb')
  let u := min T z
  have up : 0 < u := lt_min hT hz
  have ut : u ≤ T := min_le_left _ _
  have ok : ∀ t ∈ Ioo 0 u, 0 < s*f t ∧ 0 ≤ p*b t :=
    fun t ht => hz' ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  let a := u/2
  have ap : 0 < a := half_pos up
  have au : a < u := half_lt_self up
  let F := fun t => s*f t
  have cf : Continuous F := continuous_const.mul hf
  have cp : 0 < prim F a := prim_pos cf ap (fun t ht => (ok t ⟨ht.1,ht.2.trans au⟩).1)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr au.le) hD.continuousOn
  have dp := hpos x ⟨ap.le.trans hx.1,hx.2.trans ut⟩
  obtain ⟨K,hK⟩ := exists_gt (max 1 (M / (D x * (u-a))))
  have k1 : 1 < K := (le_max_left _ _).trans_lt hK
  have target := (div_lt_iff₀ (mul_pos dp (sub_pos.mpr au))).mp ((le_max_right _ _).trans_lt hK)
  obtain ⟨r,hr⟩ := exists_gt (max 0 ((K+T)/prim F a))
  have rp : 0 < r := (le_max_left _ _).trans_lt hr
  have big := (div_lt_iff₀ cp).mp ((le_max_right _ _).trans_lt hr)
  let w := p*r
  refine ⟨w, lt_of_lt_of_le (b := D x * K * (u-a)) (by linarith only [target]) ?_⟩
  apply energy_lower hD (flow w).1 hpos ap.le au.le ut
  intro t ht
  have ht0 := ap.trans ht.1
  have g := gain hb hf (flow w) rfl hp rp ok ut t ⟨ht0.le,ht.2.le⟩
  have cm := prim_mono cf ht.1.le (fun y hy =>
    (ok y ⟨ap.trans hy.1,hy.2.trans ht.2⟩).1.le)
  have gs : K+T < s*p*(v w t - t) :=
    big.trans_le ((mul_le_mul_of_nonneg_left cm rp.le).trans g)
  have bounds : -1 ≤ s*p ∧ s*p ≤ 1 := by
    have e : (s*p)^2 = 1 := by rw [mul_pow,hs,hp,one_mul]
    constructor <;> nlinarith [sq_nonneg (s*p-1),sq_nonneg (s*p+1)]
  have g' : K < s*p*v w t := by
    have h := mul_le_mul_of_nonneg_right bounds.1 ht0.le
    linarith only [gs,h,ht.2,ut]
  have sq : K ≤ v w t ^ 2 := by
    have step : 0 ≤ (v w t - s*p)^2 := sq_nonneg _
    have e : (s*p)^2 = 1 := by rw [mul_pow,hs,hp,one_mul]
    nlinarith only [step,e,g',k1]
  exact mul_le_mul (hmin (Ioo_subset_Icc_self ht)) sq (by linarith) (hpos t ⟨ht0.le,ht.2.le.trans ut⟩).le

end Endpoint
end
end

/-! ## Transfer -/
section
open Filter Set Topology
noncomputable section
namespace Endpoint

/-- The primitive depends continuously on parameters near x. Only
    admissible neighbours need to give continuous time paths. -/
lemma stable {X : Type} [TopologicalSpace X] {x : X} {T e : ℝ} (ht : 0 < T)
    (F : X → ℝ → ℝ) (base : Continuous (F x))
    (joint : ∀ t ∈ Icc 0 T, ContinuousAt (fun z : X × ℝ => F z.1 z.2) (x,t))
    (he : 0 < e) :
    ∀ᶠ p in 𝓝 x, Continuous (F p) → prim (F x) T - e ≤ prim (F p) T := by
  let k := -(e / T)
  have hk : k < 0 := neg_neg_of_pos (div_pos he ht)
  have uniform : ∀ᶠ p in 𝓝 x, ∀ t ∈ Icc 0 T, k < F p t - F x t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t h
    have hc : ContinuousAt (fun z : X × ℝ => F z.1 z.2 - F x z.2) (x,t) :=
      (joint t h).sub (base.comp continuous_snd).continuousAt
    apply continuousAt_const.eventually_lt hc
    simpa using hk
  filter_upwards [uniform] with p hp cp
  have est := slope_bound (F := fun t => prim (F p) t - prim (F x) t)
    (G := fun t => F p t - F x t) (k := k) ht.le
    (fun t _ => (prim_deriv cp t).sub (prim_deriv base t))
    (fun t h => (hp t (Ioo_subset_Icc_self h)).le)
  simp only [prim_zero, sub_zero, k, neg_mul, div_mul_cancel₀ _ ht.ne'] at est
  linarith

/-- A common positive scale and margin. The perturbation strength
    may depend on the direction and need not be uniformly small. -/
theorem common_scale {P : Type} [TopologicalSpace P] {K : Set P} (compact : IsCompact K)
    {T : ℝ} (ht : 0 < T) (F : (ℝ × P) → ℝ → ℝ → ℝ)
    (valid : (ℝ × P) → ℝ → Prop)
    (localOK : ∀ c ∈ K, ∀ w, ∀ᶠ p in 𝓝 ((0:ℝ),c), valid p w ∧ Continuous (F p w))
    (joint : ∀ c ∈ K, ∀ w, ∀ t ∈ Icc 0 T,
      ContinuousAt (fun z : (ℝ × P) × ℝ => F z.1 w z.2) ((0,c),t))
    (growth : ∀ c ∈ K, ∃ w, prim (F (0,c) 0) T + 1 < prim (F (0,c) w) T) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ c ∈ K, ∃ w, valid (a,c) 0 ∧ valid (a,c) w ∧
      prim (F (a,c) 0) T + 1 < prim (F (a,c) w) T := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply compact.eventually_forall_of_forall_eventually
  intro c hc
  obtain ⟨w,hw⟩ := growth c hc
  let G := fun p t => F p w t - F p 0 t
  have hcont : ∀ᶠ p in 𝓝 ((0:ℝ),c), Continuous (G p) := by
    filter_upwards [localOK c hc w, localOK c hc 0] with p h g
    exact h.2.sub g.2
  have eq : ∀ᶠ p in 𝓝 ((0:ℝ),c), prim (G p) T = prim (F p w) T - prim (F p 0) T := by
    filter_upwards [localOK c hc w, localOK c hc 0] with p h g
    exact intervalIntegral.integral_sub (h.2.intervalIntegrable _ _) (g.2.intervalIntegrable _ _)
  let e := (prim (G (0,c)) T - 1) / 2
  have he : 0 < e := by
    unfold e
    rw [eq.self_of_nhds]
    apply half_pos; linarith only [hw]
  have est := stable ht G hcont.self_of_nhds
    (fun t h => (joint c hc w t h).sub (joint c hc 0 t h)) he
  filter_upwards [est,eq,hcont,localOK c hc 0,localOK c hc w] with p h ep cp hb ha
  refine ⟨w,hb.1,ha.1,?_⟩
  have l := h cp
  unfold e at l
  linarith only [l,hw,ep,eq.self_of_nhds]

/-- The factor d makes this clock 1-Lipschitz. Clipping is inactive
    on the actual paths and avoids a singularity away from them. -/
def clock (d : ℝ) (D : ℝ → ℝ) := prim (fun z => d / max d (D z))

lemma clock_deriv {d : ℝ} (hd : 0 < d) {D : ℝ → ℝ} (hD : Continuous D) (t : ℝ) :
    HasDerivAt (clock d D) (d / max d (D t)) t :=
  prim_deriv (continuous_const.div (continuous_const.max hD)
    (fun z => (hd.trans_le (le_max_left d (D z))).ne')) t

lemma clock_gap {d : ℝ} (hd : 0 < d) {D : ℝ → ℝ} (hD : Continuous D)
    {x y g : ℝ} (hg : 0 < g) (h : g < clock d D y - clock d D x) :
    g < y - x := by
  have pm : ∀ t, 0 < max d (D t) := fun t => hd.trans_le (le_max_left _ _)
  have hxy : x < y := by
    by_contra! hle
    have est := slope_bound (G := fun t => d / max d (D t)) (k := 0)
      hle (fun t _ => clock_deriv hd hD t) (fun t _ => (div_pos hd (pm t)).le)
    linarith
  have est := slope_bound (F := fun t => -clock d D t)
    (G := fun t => -(d / max d (D t))) (k := -1) hxy.le
    (fun t _ => (clock_deriv hd hD t).neg)
    (fun t _ => neg_le_neg ((div_le_iff₀ (pm t)).mpr (by rw [one_mul]; exact le_max_left _ _)))
  change -1 * (y - x) ≤ -clock d D y - -clock d D x at est
  linarith

/-- Only the measured component of the positive-scale system is needed.
    For the transverse displacement take v = u / D(y). -/
def Measured (D y v : ℝ → ℝ) (a T d : ℝ) : Prop :=
  y 0 = 0 ∧ Continuous y ∧ Continuous v ∧
  ∀ t ∈ Icc 0 T, d ≤ D (y t) ∧
    HasDerivAt y (D (y t) + a^2 * (D (y t) * v t)^2) t

theorem clock_identity {D y v : ℝ → ℝ} {a T d : ℝ}
    (ht : 0 < T) (hd : 0 < d) (hD : Continuous D) (path : Measured D y v a T d) :
    clock d D (y T) = d * (T + a^2 * energy (D ∘ y) v T) := by
  let F := fun t => D (y t) * v t ^ 2
  have cf : Continuous F := (hD.comp path.2.1).mul (path.2.2.1.pow 2)
  let H := fun t => clock d D (y t) - d * (t + a^2 * prim F t)
  have Hz : H 0 = 0 := by simp [H,path.1,clock,prim_zero]
  have dz : ∀ t ∈ Icc 0 T, HasDerivAt H 0 t := by
    intro t h
    obtain ⟨hl,dy⟩ := path.2.2.2 t h
    have dn := (hd.trans_le hl).ne'
    have lhs := (clock_deriv hd hD (y t)).comp t dy
    have rhs := ((hasDerivAt_id' t).add ((prim_deriv cf t).const_mul (a^2))).const_mul d
    convert lhs.sub rhs using 1 <;> try rfl
    rw [max_eq_right hl]
    dsimp [F]
    field_simp
    ring
  obtain ⟨x,_,e⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) ht
    (fun t h => (dz t h).continuousAt.continuousWithinAt)
    (fun t h => dz t (Ioo_subset_Icc_self h))
  rw [Hz,sub_zero,sub_zero] at e
  have last : H T = 0 := by simpa using (div_eq_iff ht.ne').mp e.symm
  exact sub_eq_zero.mp last

end Endpoint
end
end

/-! ## Endpoint -/
section
open Filter Set Topology
noncomputable section
namespace Endpoint

/-- All directions use one base endpoint. The predicate good can record
    additional admissibility conditions on the full witness fields.
    The local hypotheses hold for each fixed w, with no global uniform
    radius of continuity or smallness in w imposed. -/
structure Family {P : Type} [TopologicalSpace P] (K : Set P) (D : ℝ → ℝ)
    (T d : ℝ) (Y V : (ℝ × P) → ℝ → ℝ → ℝ) (base : ℝ → ℝ)
    (good : (ℝ × P) → ℝ → Prop) : Prop where
  compact : IsCompact K
  time_pos : 0 < T
  floor_pos : 0 < d
  weight : Continuous D
  base_eq : ∀ a, ∀ c ∈ K, Y (a,c) 0 T = base a
  paths : ∀ c ∈ K, ∀ w, ∀ᶠ p in 𝓝 ((0:ℝ),c),
    good p w ∧ Measured D (Y p w) (V p w) p.1 T d
  joint_y : ∀ c ∈ K, ∀ w, ∀ t ∈ Icc 0 T,
    ContinuousAt (fun z : (ℝ × P) × ℝ => Y z.1 w z.2) ((0,c),t)
  joint_v : ∀ c ∈ K, ∀ w, ∀ t ∈ Icc 0 T,
    ContinuousAt (fun z : (ℝ × P) × ℝ => V z.1 w z.2) ((0,c),t)
  limit_y : ∀ c ∈ K, ∀ w, Y (0,c) w = Y (0,c) 0
  trace : ∀ c ∈ K, ∃ f b : ℝ → ℝ, Continuous f ∧ Continuous b ∧
    AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ b 0 ∧ (¬ ∀ᶠ t in 𝓝 (0:ℝ), f t = 0) ∧
    ∀ w, Evolves f b (V (0,c) w) w T

variable {P : Type} [TopologicalSpace P] {K : Set P} {D : ℝ → ℝ}
    {T d : ℝ} {Y V : (ℝ × P) → ℝ → ℝ → ℝ} {base : ℝ → ℝ}
    {good : (ℝ × P) → ℝ → Prop}

/-- For all sufficiently small positive scales, every direction admits
    a strict increase of the actual endpoint by more than d a^2. -/
theorem separation (H : Family K D T d Y V base good) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ c ∈ K, ∃ w, good (a,c) 0 ∧ good (a,c) w ∧
      base a + d * a^2 < Y (a,c) w T := by
  let F := fun p w t => D (Y p w t) * (V p w t)^2
  let valid := fun p w => good p w ∧ Measured D (Y p w) (V p w) p.1 T d
  have localOK : ∀ c ∈ K, ∀ w, ∀ᶠ p in 𝓝 ((0:ℝ),c), valid p w ∧ Continuous (F p w) := by
    intro c hc w
    filter_upwards [H.paths c hc w] with p hp
    exact ⟨hp,(H.weight.comp hp.2.2.1).mul (hp.2.2.2.1.pow 2)⟩
  have joint : ∀ c ∈ K, ∀ w, ∀ t ∈ Icc 0 T,
      ContinuousAt (fun z : (ℝ × P) × ℝ => F z.1 w z.2) ((0,c),t) := by
    intro c hc w t ht
    exact (H.weight.continuousAt.comp (H.joint_y c hc w t ht)).mul
      ((H.joint_v c hc w t ht).pow 2)
  have growth : ∀ c ∈ K, ∃ w, prim (F (0,c) 0) T + 1 < prim (F (0,c) w) T := by
    intro c hc
    obtain ⟨f,b,hf,hb,af,ab,nz,flow⟩ := H.trace c hc
    have path := (H.paths c hc 0).self_of_nhds.2
    have hp : ∀ t ∈ Icc 0 T, 0 < (D ∘ Y (0,c) 0) t :=
      fun t h => H.floor_pos.trans_le (path.2.2.2 t h).1
    obtain ⟨w,hw⟩ := unbounded H.time_pos (H.weight.comp path.2.1) hp hf hb af ab nz flow
      (prim (F (0,c) 0) T + 1)
    refine ⟨w, ?_⟩
    change _ < energy (D ∘ Y (0,c) w) (V (0,c) w) T
    rw [H.limit_y c hc w]
    exact hw
  filter_upwards [common_scale H.compact H.time_pos F valid localOK joint growth,
    self_mem_nhdsWithin] with a ha hap
  intro c hc
  obtain ⟨w,h0,hw,hgap⟩ := ha c hc
  refine ⟨w,h0.1,hw.1,?_⟩
  rw [← H.base_eq a c hc, add_comm, ← lt_sub_iff_add_lt]
  apply clock_gap H.floor_pos H.weight (mul_pos H.floor_pos (pow_pos hap 2))
  rw [clock_identity H.time_pos H.floor_pos H.weight hw.2,
    clock_identity H.time_pos H.floor_pos H.weight h0.2]
  change d*a^2 < d * (T + a^2 * prim (F (a,c) w) T) - d * (T + a^2 * prim (F (a,c) 0) T)
  have est := mul_lt_mul_of_pos_left hgap (mul_pos H.floor_pos (pow_pos hap 2))
  linarith only [est]

/-- The scale and the dilation are fixed before any direction is
    selected. The dilation may depend on the requested error. -/
theorem amplify (H : Family K D T d Y V base good) {ε : ℝ} (he : 0 ≤ ε) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ ∀ c ∈ K, ∃ w, good (a,c) 0 ∧ good (a,c) w ∧
      R * base a + 2 * ε < R * Y (a,c) w T := by
  obtain ⟨a,hs,hap⟩ := ((separation H).and self_mem_nhdsWithin).exists
  have ha : 0 < a := hap
  have hpos := mul_pos H.floor_pos (pow_pos ha 2)
  obtain ⟨R,hr⟩ := exists_gt (2 * ε / (d * a^2))
  have rp : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) hpos.le) hr
  have big := (div_lt_iff₀ hpos).mp hr
  refine ⟨a,R,ha,rp,?_⟩
  intro c hc
  obtain ⟨w,h0,hw,hg⟩ := hs c hc
  exact ⟨w,h0,hw,by linarith only [big,mul_lt_mul_of_pos_left hg rp]⟩

end Endpoint

namespace Endpoint
open FlowCost
abbrev Dir (m : ℕ) := Fin m → ℝ
def sphere (m : ℕ) := {h : Dir m | ‖h‖ = 1}
def coord {m : ℕ} (j : ℕ) (u : Dir m) : ℝ := if h : j < m then u ⟨j,h⟩ else 0
def basis {m : ℕ} (j : ℕ) : Dir m := fun i => if i.val = j then 1 else 0
def upd (a x y : ℝ) := x - a*y
def mix {m : ℕ} (a : ℝ) (u v : Dir m) : Dir m := u - a • v

variable {m : ℕ} {I Q B S : Type}

lemma frame (ev : Q → Dir m →ₗ[ℝ] ℝ) :
    Frame (fun q h => ev q h) coord basis 0 upd mix m := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y hy
    exact ⟨x/y, by simp [upd, div_mul_cancel₀ _ hy]⟩
  · intros; simp [upd]
  · intro q a u v
    simp [mix,upd]
  · intro j a u v
    unfold coord
    split <;> simp [mix,upd]
  · intro i hi
    simp [coord, basis,hi]
  · intro i j hi _ ne
    simp [coord,basis,hi,ne]

/-- Every m-dimensional scalar linear probe model admitting the
    indicated scaled witnesses has the lower bound. No interpolation
    assumption is needed in this direction. -/
theorem adaptiveLower {T d : ℝ} {D : ℝ → ℝ}
    {Y V : (ℝ × Dir m) → ℝ → ℝ → ℝ} {base : ℝ → ℝ}
    {good : (ℝ × Dir m) → ℝ → Prop}
    (H : Family (sphere m) D T d Y V base good)
    (readout : I → Q → B) (output : I → ℝ)
    (realize : ∀ a R : ℝ, 0 < a → 0 < R →
      ∃ i : I, output i = R * base a ∧ ∃ ev : Q → Dir m →ₗ[ℝ] ℝ,
      ∀ c ∈ sphere m, ∀ w, good (a,c) 0 → good (a,c) w →
      ∃ j : I, output j = R * Y (a,c) w T ∧
        ∀ q, ev q c = 0 → readout i q = readout j q)
    {ε : ℝ} (he : 0 ≤ ε) {k : ℕ}
    (alg : Can readout (fun i z => |output i - z| ≤ ε) k (fun _ => True)) :
    m ≤ k := by
  obtain ⟨a,R,ha,hr,sep⟩ := amplify H he
  obtain ⟨i,hi,ev,hev⟩ := realize a R ha hr
  refine FlowCost.adaptive_lower readout _ _ _ _ _ _ _ m k (frame ev) ⟨i,?_⟩ alg
  rintro h ⟨n,hn⟩
  have hnz : h ≠ 0 := by
    intro eq
    simp [eq,coord] at hn
  let c := ‖h‖⁻¹ • h
  have hc : c ∈ sphere m := by
    change ‖‖h‖⁻¹ • h‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)]
  obtain ⟨w,h0,hw,gap⟩ := sep c hc
  obtain ⟨j,hj,hq⟩ := hev c hc w h0 hw
  refine ⟨j,fun q hq0 => hq q ?_,?_⟩
  · change ev q h = 0 at hq0
    simp [c,hq0]
  · intro z zi zj
    have l := (abs_le.mp zi).1
    have u := (abs_le.mp zj).2
    linarith only [l,u,hi,hj,gap]

end Endpoint
end
end

/-! ## Trace -/
section
/- Independence of the finite exponential expansion of the trace.
   Index only the terms with nonzero affine coefficients. -/
noncomputable section
namespace Trace
open Set Filter Topology

lemma decay {c : ℝ} (hc : 0 < c) (A B : ℝ) :
    Tendsto (fun t => (A + t*B) * Real.exp (-(c*t))) atTop (𝓝 0) := by
  have top : Tendsto (fun t : ℝ => c*t) atTop atTop := tendsto_id.const_mul_atTop hc
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp top
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp top
  have sum := (h0.const_mul A).add (h1.const_mul (B/c))
  rw [mul_zero,mul_zero,add_zero] at sum
  apply sum.congr'
  filter_upwards with t
  simp only [Function.comp_apply,pow_zero,pow_one]
  field_simp

lemma affine_zero {G : ℝ → ℝ} {a b h : ℝ} (hg : Tendsto G atTop (𝓝 h)) (hn : h ≠ 0)
    (hz : Tendsto (fun t => (a+t*b)*G t) atTop (𝓝 0)) :
    a = 0 ∧ b = 0 := by
  have ha := hz.div hg hn
  have hab : Tendsto (fun t : ℝ => a+t*b) atTop (𝓝 0) := by
    rw [zero_div] at ha
    apply ha.congr'
    filter_upwards [hg.eventually (eventually_ne_nhds hn)] with t ht
    exact mul_div_cancel_right₀ _ ht
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl := (hab.sub_const a).mul hi
  rw [mul_zero] at hl
  have hb : Tendsto (fun _ : ℝ => b) atTop (𝓝 0) := by
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [add_sub_cancel_left]
    field_simp
  have ez : b = 0 := tendsto_nhds_unique tendsto_const_nhds hb
  rw [ez] at hab
  simp only [mul_zero,add_zero] at hab
  exact ⟨tendsto_nhds_unique tendsto_const_nhds hab,ez⟩

theorem independent {ι : Type} (s : Finset ι) (ne : s.Nonempty)
    (A B rate : ι → ℝ) (G : ι → ℝ → ℝ)
    (coeff : ∀ i ∈ s, A i ≠ 0 ∨ B i ≠ 0)
    (distinct : Set.InjOn rate (s : Set ι))
    (lim : ∀ i ∈ s, ∃ h : ℝ, h ≠ 0 ∧ Tendsto (G i) atTop (𝓝 h)) :
    ¬ ∀ t : ℝ, (∑ i ∈ s, (A i + t * B i) * G i t * Real.exp (-(rate i * t))) = 0 := by
  classical
  intro zero
  obtain ⟨i,hi,low⟩ := s.exists_min_image rate ne
  let term := fun (t : ℝ) j => (A j + t * B j) * G j t * Real.exp (-((rate j-rate i)*t))
  have hz : ∀ t, (∑ j ∈ s, term t j) = 0 := by
    intro t
    have e := congrArg (fun x => x * Real.exp (rate i*t)) (zero t)

    rw [Finset.sum_mul,zero_mul] at e
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro j _
    unfold term
    rw [mul_assoc, mul_assoc]
    simp only [mul_assoc,← Real.exp_add]
    ring_nf
  have ht : Tendsto (fun t => ∑ j ∈ s.erase i, term t j) atTop (𝓝 0) := by
    have tail : ∀ j ∈ s.erase i, Tendsto (fun t => term t j) atTop (𝓝 0) := by
      intro j hj
      obtain ⟨ne',hj'⟩ := Finset.mem_erase.mp hj
      have cp : 0 < rate j - rate i :=
        sub_pos.mpr (lt_of_le_of_ne (low j hj') (fun eq => ne' (distinct hi hj' eq).symm))
      obtain ⟨h,_,hg⟩ := lim j hj'
      have e := (decay cp (A j) (B j)).mul hg
      rw [zero_mul] at e
      exact e.congr (fun t => by unfold term; ring)
    simpa using tendsto_finsetSum (s.erase i) tail
  have main : Tendsto (fun t => (A i+t*B i)*G i t) atTop (𝓝 0) := by
    have l := ht.neg
    rw [neg_zero] at l
    apply l.congr'
    filter_upwards with t
    have h := Finset.add_sum_erase s (fun j => term t j) hi
    rw [hz] at h
    have he := (eq_neg_of_add_eq_zero_left h).symm
    simpa [term] using he
  obtain ⟨h,hn,hg⟩ := lim i hi
  obtain ⟨a,b⟩ := affine_zero hg hn main
  exact (coeff i hi).elim (fun ha => ha a) (fun hb => hb b)

lemma rate_lt {C μ ν : ℝ} (hc : 1 ≤ C) (hm : μ < 1) (hn : 0 ≤ ν)
    {i j : ℕ} (h : i < j) : μ + C*i < ν + C*j := by
  have hn' : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left hn' (show 0 ≤ C by linarith)]

/-- The nonzero terms of the expansion in powers of (1-Z) and
    exponentials cannot give a vanishing analytic germ. This requires
    only a nonzero scaled limit of 1-Z and distinct rate/order pairs. -/
theorem graph_trace {ι : Type} (s : Finset ι) (ne : s.Nonempty)
    {f Z : ℝ → ℝ} (analytic : AnalyticOnNhd ℝ f univ)
    {C h : ℝ} (hc : 1 ≤ C) (hn : h ≠ 0)
    (lim : Tendsto (fun t => Real.exp (C*t)*(1-Z t)) atTop (𝓝 h))
    (A B ν : ι → ℝ) (j : ι → ℕ)
    (coeff : ∀ i ∈ s, A i ≠ 0 ∨ B i ≠ 0)
    (unit : ∀ i ∈ s, 0 ≤ ν i ∧ ν i < 1)
    (uniq : Set.InjOn (fun i => (ν i, j i)) (s : Set ι))
    (multiplier : ℝ → ℝ)
    (expansion : ∀ t, multiplier t * f t =
      ∑ i ∈ s, (A i + t * B i) * (1-Z t)^(j i) * Real.exp (-(ν i*t))) :
    ¬ ∀ᶠ t in 𝓝 (0:ℝ), f t = 0 := by
  intro zero
  have hz : EqOn f 0 univ :=
    analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) zero
  let rate := fun i => ν i + C * j i
  have dist : Set.InjOn rate (s : Set ι) := by
    intro x hx y hy he
    unfold rate at he
    rcases lt_trichotomy (j x) (j y) with l | e | g
    · exact False.elim ((rate_lt hc (unit x hx).2 (unit y hy).1 l).ne he)
    · rw [e] at he
      exact uniq hx hy (Prod.ext (add_right_cancel he) e)
    · exact False.elim ((rate_lt hc (unit y hy).2 (unit x hx).1 g).ne he.symm)
  let G := fun i t => (Real.exp (C*t)*(1-Z t))^(j i)
  apply independent s ne A B rate G coeff dist (fun i _ =>
    ⟨h^(j i),pow_ne_zero _ hn,lim.pow _⟩)
  intro t
  have e := expansion t
  have z : f t = 0 := hz (mem_univ t)
  rw [z,mul_zero] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e.symm
  intro i _
  unfold G rate
  rw [mul_pow,← Real.exp_nat_mul]
  have re : Real.exp ((j i : ℝ) * (C*t)) * Real.exp (-((ν i+C*j i)*t)) =
      Real.exp (-(ν i*t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← re]
  ring

end Trace
end
end

/-! ## Decay -/
section
noncomputable section
namespace Trace
open Set Filter Topology Endpoint

/-- Two elementary bounds for the truncated geometric sum. -/
lemma speed_bounds (n : ℕ) {z : ℝ} (hz : 0 ≤ z) (hl : z ≤ 1) :
    (n:ℝ) * z^n * (1-z) ≤ 1-z^n ∧ 1-z^n ≤ (n:ℝ) * (1-z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have step : z^n*z ≤ z^n := mul_le_of_le_one_right (pow_nonneg hz _) hl
    have low := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right step (show 0 ≤ (n:ℝ)+1 by linarith)) (sub_nonneg.mpr hl)
    have high := mul_le_mul_of_nonneg_right
      (pow_le_one₀ hz hl : z^n ≤ 1) (sub_nonneg.mpr hl)
    constructor <;> nlinarith only [ih.1,ih.2,low,high]

lemma increasing {f g : ℝ → ℝ} (h : ∀ t, 0 ≤ t → HasDerivAt f (g t) t ∧ 0 ≤ g t)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
  have est := slope_bound (G := g) (k := 0) hxy
    (fun t ht => (h t (hx.trans ht.1)).1) (fun t ht => (h t (hx.trans ht.1.le)).2)
  rw [zero_mul] at est
  exact sub_nonneg.mp est

/-- No asymptotic expansion of an inverse integral is required.
    The increasing function exp(n t)(1-Z) is bounded above because
    exp(n(t-Z))(1-Z) is decreasing. -/
theorem scaled_limit {Z : ℝ → ℝ} (n : ℕ) (start : Z 0 = 0)
    (bounds : ∀ t, 0 ≤ t → Z t ∈ Icc 0 1)
    (dz : ∀ t, 0 ≤ t → HasDerivAt Z (1-Z t^n) t) :
    ∃ h : ℝ, h ≠ 0 ∧ Tendsto (fun t => Real.exp ((n:ℝ)*t)*(1-Z t)) atTop (𝓝 h) := by
  let F := fun t => Real.exp ((n:ℝ)*t)*(1-Z t)
  let G := fun t => Real.exp ((n:ℝ)*(t-Z t))*(1-Z t)
  have lower : ∀ x y, 0 ≤ x → x ≤ y → F x ≤ F y := by
    intro x y hx hxy
    apply increasing (g := fun t => Real.exp ((n:ℝ)*t) *
      (n*(1-Z t) - (1-Z t^n))) _ hx hxy
    intro t ht
    constructor
    · convert ((hasDerivAt_id' t).const_mul (n:ℝ)).exp.mul
        ((hasDerivAt_const t (1:ℝ)).sub (dz t ht)) using 1
      simp only [Pi.sub_apply]; ring
    · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
        (speed_bounds n (bounds t ht).1 (bounds t ht).2).2)
  have upper : ∀ y, 0 ≤ y → G y ≤ 1 := by
    intro y hy
    have g0 : G 0 = 1 := by simp [G,start]
    rw [← g0,← neg_le_neg_iff]
    apply increasing (f := fun t => -G t)
      (g := fun t => Real.exp ((n:ℝ)*(t-Z t)) * ((1-Z t^n) - n*Z t^n*(1-Z t)))
      _ le_rfl hy
    intro t ht
    constructor
    · convert ((((hasDerivAt_id' t).sub (dz t ht)).const_mul (n:ℝ)).exp.mul
        ((hasDerivAt_const t (1:ℝ)).sub (dz t ht))).neg using 1
      simp only [Pi.sub_apply]; ring
    · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
        (speed_bounds n (bounds t ht).1 (bounds t ht).2).1)
  let W := fun t => F (max 0 t)
  have mono : Monotone W := fun _ _ h => lower _ _ (le_max_left _ _) (max_le_max le_rfl h)
  have bounded : BddAbove (range W) := by
    refine ⟨Real.exp n,?_⟩
    rintro _ ⟨s,rfl⟩
    let t := max 0 s
    have hp : 0 ≤ t := le_max_left _ _
    have he : F t = Real.exp ((n:ℝ)*Z t) * G t := by
      unfold G F
      rw [← mul_assoc,← Real.exp_add]
      ring_nf
    change F t ≤ _
    rw [he]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (upper _ hp)).trans
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) (bounds _ hp).2))
  refine ⟨⨆ t, W t,?_,?_⟩
  · have hlo := le_ciSup bounded (0:ℝ)
    have hw : W 0 = 1 := by simp [W,F,start]
    rw [hw] at hlo
    exact (zero_lt_one.trans_le hlo).ne'
  · apply (tendsto_atTop_ciSup mono bounded).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [W,F,max_eq_right ht]

end Trace

namespace Trace
open Set Filter Topology

/-- After collecting powers of 1-Z and the exponential frequencies,
    at least one pair of affine coefficients is nonzero. -/
def Expansion (Z f : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (A B ν : ι → ℝ) (j : ι → ℕ) (multiplier : ℝ → ℝ),
    (∃ i ∈ s, A i ≠ 0 ∨ B i ≠ 0) ∧ (∀ i ∈ s, 0 ≤ ν i ∧ ν i < 1) ∧
    Set.InjOn (fun i => (ν i, j i)) (s : Set ι) ∧
    ∀ t, multiplier t * f t =
      ∑ i ∈ s, (A i + t * B i) * (1-Z t)^(j i) * Real.exp (-(ν i*t))

theorem nonzero {Z f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (start : Z 0 = 0)
    (bounds : ∀ t, 0 ≤ t → Z t ∈ Icc 0 1)
    (dz : ∀ t, 0 ≤ t → HasDerivAt Z (1-Z t^n) t)
    (af : AnalyticOnNhd ℝ f univ) (expansion : Expansion Z f) :
    ¬ ∀ᶠ t in 𝓝 (0:ℝ), f t = 0 := by
  classical
  obtain ⟨h,hpos,lim⟩ := scaled_limit n start bounds dz
  obtain ⟨ι,s,A,B,ν,j,M,⟨i,hi,ci⟩,unit,inj,eq⟩ := expansion
  let L := s.filter (fun i => A i ≠ 0 ∨ B i ≠ 0)
  have incl : L ⊆ s := Finset.filter_subset _ _
  have sub : (L : Set ι) ⊆ (s : Set ι) := fun _ h => incl h
  refine graph_trace L ⟨i,Finset.mem_filter.mpr ⟨hi,ci⟩⟩ af
    (by exact_mod_cast hn : 1 ≤ (n:ℝ)) hpos lim A B ν j
    (fun _ hx => (Finset.mem_filter.mp hx).2) (fun _ hx => unit _ (incl hx))
    (inj.mono sub) M ?_
  intro t
  rw [eq t]
  symm
  apply Finset.sum_subset incl
  intro i hi hx
  have hc : ¬ (A i ≠ 0 ∨ B i ≠ 0) := fun h => hx (Finset.mem_filter.mpr ⟨hi,h⟩)
  push Not at hc
  simp [hc.1,hc.2]
end Trace
end
end

/-! ## Rescaled -/
section
/- The rescaled graph equations. k is the degree
   of the graph y^k. The polynomial field has degree at most k+1. -/
noncomputable section
namespace Graph
open Endpoint Set Filter Topology

def D (k : ℕ) (y : ℝ) := 1 - (y^k)^2
def q (k : ℕ) (y : ℝ) := (k:ℝ) * y^(k-1)

lemma contD (k : ℕ) : Continuous (D k) := by unfold D; fun_prop

/-- The measured equation before and after the transverse rescaling. -/
lemma speed (k : ℕ) (a y u : ℝ) :
    1 + (y^k+a*u)^2 - 2*(y^k+a*u)*y^k = D k y + a^2*u^2 := by
  unfold D; ring

/-- Recover the original first component x = y^k + a u, including
    its derivative. g and l are the perturbations evaluated at time t. -/
theorem lift {k : ℕ} {a w t g l : ℝ} {y u : ℝ → ℝ}
    (dy : HasDerivAt y (D k (y t) + a^2 * u t^2) t)
    (du : HasDerivAt u (1 - (y t ^ k + a*u t)^2 -
        2*q k (y t)*(y t ^ k + a*u t)*u t + w*(g + u t*l)) t) :
    HasDerivAt (fun s => y s ^ k + a*u s)
      ((q k (y t) + a)*(1 - (y t ^ k + a*u t)^2) +
        w*(a*g + ((y t ^ k + a*u t) - y t ^ k)*l)) t := by
  convert (dy.pow k).add (du.const_mul a) using 1
  unfold D q
  ring

def normal (k : ℕ) (d : ℝ) (y u : ℝ → ℝ) (t : ℝ) :=
  u t / max d (D k (y t))

lemma measured {k : ℕ} {d a T : ℝ} {y u : ℝ → ℝ}
    (hd : 0 < d) (y0 : y 0 = 0) (cy : Continuous y) (cu : Continuous u)
    (lower : ∀ t ∈ Icc 0 T, d < D k (y t))
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (D k (y t) + a^2 * u t^2) t) :
    Measured (D k) y (normal k d y u) a T d := by
  refine ⟨y0,cy,cu.div (continuous_const.max ((contD k).comp cy))
    (fun z => (hd.trans_le (le_max_left d (D k (y z)))).ne'),?_⟩
  intro t ht
  have h := lower t ht
  refine ⟨h.le,?_⟩
  unfold normal
  rw [max_eq_right h.le,mul_div_cancel₀ _ (hd.trans h).ne']
  exact dy t ht

def signal (k : ℕ) (Z g b : ℝ → ℝ) (t : ℝ) := g t / D k (Z t) + t * b t

lemma normalized {k : ℕ} {d w t : ℝ} {Z U g b : ℝ → ℝ}
    (hd : 0 < d) (h : d < D k (Z t))
    (dz : HasDerivAt Z (D k (Z t)) t)
    (du : HasDerivAt U (D k (Z t) - 2*q k (Z t)*Z t^k*U t +
      w*(g t + U t*b t)) t) :
    HasDerivAt (normal k d Z U)
      (1+w*(signal k Z g b t + b t * (normal k d Z U t - t))) t := by
  have dn := (hd.trans h).ne'
  have dd : HasDerivAt (fun s => D k (Z s))
      (-2*q k (Z t)*Z t^k * D k (Z t)) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((dz.pow k).pow 2) using 1 <;> try rfl
    unfold q
    norm_num
    ring
  have nh : ∀ᶠ s in 𝓝 t, d < D k (Z s) := dd.continuousAt.eventually (lt_mem_nhds h)
  have eq : normal k d Z U =ᶠ[𝓝 t] (fun s => U s / D k (Z s)) := by
    filter_upwards [nh] with s hs
    simp [normal,max_eq_right hs.le]
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  convert du.div dd dn using 1
  unfold signal normal
  rw [max_eq_right h.le]
  field_simp
  ring

/-- Input to the analytic reduction. No energy change, finite-scale
    endpoint gap, or uniform-in-w convergence is assumed. The
    finite trace expansion and local ODE family remain explicit inputs. -/
structure Data {P : Type} [TopologicalSpace P] (K : Set P) (k : ℕ)
    (T : ℝ) (Z : ℝ → ℝ) (Y U : (ℝ × P) → ℝ → ℝ → ℝ) (base : ℝ → ℝ)
    (good : (ℝ × P) → ℝ → Prop) : Prop where
  compact : IsCompact K
  time_pos : 0 < T
  positive : ∀ t, 0 < D k (Z t)
  cont : Continuous Z
  degree : 1 ≤ k
  start : Z 0 = 0
  bounds : ∀ t, 0 ≤ t → Z t ∈ Icc 0 1
  analytic : AnalyticOnNhd ℝ Z univ
  dz : ∀ t, 0 ≤ t → HasDerivAt Z (D k (Z t)) t
  initial : ∀ c ∈ K, ∀ w, Y (0,c) w = Z
  base_eq : ∀ a, ∀ c ∈ K, Y (a,c) 0 T = base a
  paths : ∀ c ∈ K, ∀ w, ∀ᶠ p in 𝓝 ((0:ℝ),c),
    good p w ∧ Y p w 0 = 0 ∧ Continuous (Y p w) ∧ Continuous (U p w) ∧
    ∀ t ∈ Icc 0 T, HasDerivAt (Y p w) (D k (Y p w t) + p.1^2 * U p w t ^ 2) t
  joint_y : ∀ c ∈ K, ∀ w, ∀ t ∈ Icc 0 T,
    ContinuousAt (fun z : (ℝ × P) × ℝ => Y z.1 w z.2) ((0,c),t)
  joint_u : ∀ c ∈ K, ∀ w, ∀ t ∈ Icc 0 T,
    ContinuousAt (fun z : (ℝ × P) × ℝ => U z.1 w z.2) ((0,c),t)
  trace : ∀ c ∈ K, ∃ g b : ℝ → ℝ, Continuous g ∧ Continuous b ∧
    AnalyticOnNhd ℝ g univ ∧ AnalyticOnNhd ℝ b univ ∧
    Trace.Expansion Z (signal k Z g b) ∧
    ∀ w, U (0,c) w 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt (U (0,c) w)
      (D k (Z t) - 2*q k (Z t)*Z t^k*U (0,c) w t +
        w*(g t + U (0,c) w t*b t)) t

variable {P : Type} [TopologicalSpace P] {K : Set P} {k : ℕ} {T : ℝ}
    {Z : ℝ → ℝ} {Y U : (ℝ × P) → ℝ → ℝ → ℝ} {base : ℝ → ℝ}
    {good : (ℝ × P) → ℝ → Prop}

theorem reduce (H : Data K k T Z Y U base good) :
    ∃ d : ℝ, Family K (D k) T d Y
      (fun p w => normal k d (Y p w) (U p w)) base good := by
  obtain ⟨x,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr H.time_pos.le) ((contD k).comp H.cont).continuousOn
  let d := D k (Z x) / 2
  have hd : 0 < d := half_pos (H.positive x)
  have hlo : ∀ t ∈ Icc 0 T, d < D k (Z t) :=
    fun t ht => (half_lt_self (H.positive x)).trans_le (hmin ht)
  refine ⟨d,H.compact,H.time_pos,hd,contD k,H.base_eq,?_,H.joint_y,?_,?_,?_⟩
  · intro c hc w
    have low : ∀ᶠ p in 𝓝 ((0:ℝ),c), ∀ t ∈ Icc 0 T, d < D k (Y p w t) := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      have h := (contD k).continuousAt.comp (H.joint_y c hc w t ht)
      apply continuousAt_const.eventually_lt h
      change d < D k (Y (0,c) w t)
      rw [H.initial c hc w]
      exact hlo t ht
    filter_upwards [H.paths c hc w,low] with p hp bound
    obtain ⟨valid,z,cy,cu,dy⟩ := hp
    exact ⟨valid,measured hd z cy cu bound dy⟩
  · intro c hc w t ht
    exact (H.joint_u c hc w t ht).div
      (continuousAt_const.max ((contD k).continuousAt.comp (H.joint_y c hc w t ht)))
      (hd.trans_le (le_max_left d _)).ne'
  · intro c hc w
    rw [H.initial c hc w,H.initial c hc 0]
  · intro c hc
    obtain ⟨g,b,cg,cb,ag,ab,ex,ode⟩ := H.trace c hc
    have af : AnalyticOnNhd ℝ (signal k Z g b) univ := by
      intro t ht
      have ad : AnalyticAt ℝ (fun t => D k (Z t)) t :=
        analyticAt_const.sub (((H.analytic t ht).pow k).pow 2)
      exact ((ag t ht).div ad (H.positive t).ne').add (analyticAt_id.mul (ab t ht))
    have nz := Trace.nonzero (n := k*2) (by have := H.degree; omega) H.start H.bounds
      (fun s hs => by rw [pow_mul]; exact H.dz s hs) af ex
    refine ⟨signal k Z g b,b,?_,cb,af 0 (mem_univ _),ab 0 (mem_univ _),nz,?_⟩
    · exact (cg.div ((contD k).comp H.cont) (fun t => (H.positive t).ne')).add
        (continuous_id.mul cb)
    · intro w
      rw [H.initial c hc w]
      have cu := (H.paths c hc w).self_of_nhds.2.2.2.1
      refine ⟨cu.div (continuous_const.max ((contD k).comp H.cont))
        (fun z => (hd.trans_le (le_max_left d (D k (Z z)))).ne'),?_,?_⟩
      · simp [normal,(ode w).1]
      · intro t h
        exact normalized hd (hlo t h) (H.dz t h.1) ((ode w).2 t h)

theorem graph_gap (H : Data K k T Z Y U base good) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ c ∈ K,
      ∃ w, good (a,c) 0 ∧ good (a,c) w ∧ base a + d * a^2 < Y (a,c) w T := by
  obtain ⟨d,h⟩ := reduce H
  exact ⟨d,h.floor_pos,separation h⟩

end Graph

namespace Graph
open Endpoint FlowCost

/-- Compose the analytic graph reduction with the adaptive adversary.
    Realization describes how the measured fields embed into the input
    class, and how a scalar probe controls equality of a vector reply. -/
theorem query_lower {m k : ℕ} {I Q B : Type} {T : ℝ} {Z : ℝ → ℝ}
    {Y U : (ℝ × Dir m) → ℝ → ℝ → ℝ} {base : ℝ → ℝ}
    {good : (ℝ × Dir m) → ℝ → Prop}
    (H : Data (sphere m) k T Z Y U base good)
    (readout : I → Q → B) (output : I → ℝ)
    (realize : ∀ a R : ℝ, 0 < a → 0 < R →
      ∃ i : I, output i = R * base a ∧ ∃ ev : Q → Dir m →ₗ[ℝ] ℝ,
      ∀ c ∈ sphere m, ∀ w, good (a,c) 0 → good (a,c) w →
      ∃ j : I, output j = R * Y (a,c) w T ∧
        ∀ q, ev q c = 0 → readout i q = readout j q)
    {ε : ℝ} (he : 0 ≤ ε) {q : ℕ}
    (alg : Can readout (fun i z => |output i - z| ≤ ε) q (fun _ => True)) :
    m ≤ q := by
  obtain ⟨_,h⟩ := reduce H
  exact adaptiveLower h readout output realize he alg

end Graph
end
end

/-! ## Rates -/
section
noncomputable section
namespace Restriction

abbrev Digits (b l : ℕ) := Fin l → Fin b
variable {b l : ℕ}

def code (a : Digits b l) := ∑ i : Fin l, b^i.val * (a i).val

lemma code_step (a : Digits b (l+1)) :
    code a = b * code (fun i : Fin l => a i.succ) + (a 0).val := by
  unfold code
  rw [Fin.sum_univ_succ,Finset.mul_sum,add_comm]
  simp [pow_succ',mul_assoc]

lemma code_bound (a : Digits b l) : code a < b^l := by
  induction l with
  | zero => simp [code]
  | succ l ih =>
    rw [code_step,pow_succ']
    have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (ih (fun i => a i.succ)))
    rw [Nat.mul_succ] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left (a 0).isLt _) h

theorem code_inj (hb : 0 < b) : Function.Injective (code (b:=b) (l:=l)) := by
  induction l with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ l ih =>
    intro a c h
    rw [code_step,code_step] at h
    have low := congrArg (fun x => x % b) h
    have high := congrArg (fun x => x / b) h
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (a 0).isLt,Nat.mod_eq_of_lt (c 0).isLt] at low
    simp only [Nat.mul_add_div hb,Nat.div_eq_of_lt (a 0).isLt,Nat.div_eq_of_lt (c 0).isLt,
      Nat.add_zero] at high
    funext j
    refine Fin.cases (Fin.ext low) (fun i => ?_) j
    exact congrFun (ih high) i

def rate (a : Digits b l) : ℝ := (code a : ℝ)/(b:ℝ)^l

theorem rate_unit (hb : 0 < b) (a : Digits b l) : 0 ≤ rate a ∧ rate a < 1 := by
  have hp := pow_pos (show (0:ℝ) < b by exact_mod_cast hb) l
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,
    (div_lt_one hp).mpr (by exact_mod_cast code_bound a)⟩

theorem rate_inj (hb : 0 < b) : Function.Injective (rate (b:=b) (l:=l)) := by
  intro a c h
  have hp := pow_pos (show (0:ℝ) < b by exact_mod_cast hb) l
  have h' := (div_left_inj₀ hp.ne').mp h
  apply code_inj hb
  exact_mod_cast h'

def lambda (b : ℕ) (i : Fin l) : ℝ := (b:ℝ)^i.val / (b:ℝ)^l

/-- Reversing the coordinate order gives consecutive negative powers. -/
theorem extra_product (a : Digits b l) (t : ℝ) :
    (∏ i : Fin l, Real.exp (-(lambda b i*t)) ^ (a i).val) =
      Real.exp (-(rate a*t)) := by
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  unfold rate code lambda
  rw [Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul,Nat.cast_pow]
  ring

end Restriction
end
end

/-! ## Indices -/
section
/- A degree at most k+1 monomial in x,y and l extra variables is a
   multiset of k+1 selections with one additional symbol for slack. -/
noncomputable section
namespace Restriction

abbrev Mon (k l : ℕ) := Sym (Fin (l+3)) (k+1)
def dim (k l : ℕ) := Nat.choose ((l+2)+(k+1)) (k+1)
variable {k l : ℕ}

theorem size_monomials (k l : ℕ) : Fintype.card (Mon k l) = dim k l := by
  unfold Mon dim
  rw [Sym.card_sym_eq_choose,Fintype.card_fin]
  congr 1
  omega

def idx (k l : ℕ) : Fin (dim k l) ≃ Mon k l :=
  (Fintype.equivFinOfCardEq (size_monomials k l)).symm

def count (m : Mon k l) (i : Fin (l+3)) := Multiset.count i m.val
def slack (m : Mon k l) := count m 0
def xp (m : Mon k l) := count m (Fin.succ 0)
def yp (m : Mon k l) := count m (Fin.succ (Fin.succ 0))
def digit (m : Mon k l) : Digits (k+2) l := fun i =>
  ⟨count m i.succ.succ.succ, Nat.lt_succ_of_le ((Multiset.count_le_card _ m.val).trans_eq m.prop)⟩

lemma total (m : Mon k l) : slack m + (xp m + (yp m +
    ∑ i : Fin l, (digit m i).val)) = k+1 := by
  have h : ∑ i : Fin (l+3), count m i = k+1 :=
    (Multiset.sum_count_eq_card (m := m.val) (s := Finset.univ)
      (fun i _ => Finset.mem_univ _)).trans m.prop
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at h
  exact h

lemma ext_mon {m n : Mon k l} (hx : xp m = xp n)
    (hy : yp m = yp n) (he : digit m = digit n) : m = n := by
  have hs : slack m = slack n := by
    have e := total m
    rw [hx,hy,he] at e
    exact Nat.add_right_cancel (e.trans (total n).symm)
  apply Sym.ext
  apply Multiset.ext'
  intro i
  refine Fin.cases hs (fun j => ?_) i
  refine Fin.cases hx (fun j => ?_) j
  refine Fin.cases hy (fun j => ?_) j
  exact congrArg Fin.val (congrFun he j)

/-- If y has exponent at least k we replace y^k by the transverse
    polynomial x-y^k, leaving at most one other factor. -/
def hidden (m : Mon k l) : Prop := k ≤ yp m
instance (m : Mon k l) : Decidable (hidden m) := Nat.decLe k (yp m)
def remY (m : Mon k l) := if hidden m then yp m - k else yp m
def graphPower (m : Mon k l) := k*xp m + remY m

theorem affine_rem {m : Mon k l} (h : hidden m) :
    xp m + remY m + (∑ i : Fin l, (digit m i).val) ≤ 1 := by
  rw [remY,ite_eq_left h]
  have H := total m
  unfold hidden at h
  omega

lemma rem_lt (hk : 2 ≤ k) (m : Mon k l) : remY m < k := by
  by_cases h : hidden m
  · have := affine_rem h
    omega
  · rw [remY,ite_eq_right h]
    exact lt_of_not_ge h

theorem distinct (hk : 2 ≤ k) {m n : Mon k l} (h : hidden m ↔ hidden n)
    (hd : digit m = digit n) (hp : graphPower m = graphPower n) : m = n := by
  have hk0 : 0 < k := by omega
  have hh := congrArg (fun x => x / k) hp
  have hr := congrArg (fun x => x % k) hp
  simp only [graphPower,Nat.mul_add_div hk0,Nat.div_eq_of_lt (rem_lt hk m),
    Nat.div_eq_of_lt (rem_lt hk n),Nat.add_zero] at hh
  simp only [graphPower,Nat.mul_add_mod,Nat.mod_eq_of_lt (rem_lt hk m),
    Nat.mod_eq_of_lt (rem_lt hk n)] at hr
  apply ext_mon hh _ hd
  unfold remY hidden at hr
  unfold hidden at h
  split at hr <;> split at hr <;> omega

end Restriction
end
end

/-! ## Expansion -/
section
/- Turn a finite family of univariate polynomials into the exact trace
   certificate required by Graph.Data. -/
noncomputable section
namespace Restriction
open Polynomial Filter Topology Set

def shift (p : ℝ[X]) := p.comp (1-X)

lemma involution (p : ℝ[X]) : shift (shift p) = p := by
  simp [shift,comp_assoc,sub_comp]

lemma expand {N : ℕ} (p : ℝ[X]) (h : (shift p).natDegree < N) (z : ℝ) :
    p.eval z = ∑ n ∈ Finset.range N, (shift p).coeff n * (1-z)^n := by
  rw [← eval_eq_sum_range' h]
  simp [shift,eval_comp]

lemma seen {N : ℕ} (p : ℝ[X]) (h : (shift p).natDegree < N) (hp : p ≠ 0) :
    ∃ n ∈ Finset.range N, (shift p).coeff n ≠ 0 := by
  by_contra! hz
  have he : shift p = 0 := by
    ext i
    by_cases hi : i < N
    · simpa using hz i (Finset.mem_range.mpr hi)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
  apply hp
  rw [← involution p,he]
  simp [shift]

def series {ι : Type} (s : Finset ι) (A : ι → ℝ[X]) (ν : ι → ℝ) (Z : ℝ → ℝ)
    (t : ℝ) := ∑ i ∈ s, (A i).eval (Z t) * Real.exp (-(ν i*t))

theorem polynomial_expansion {ι : Type} (s : Finset ι) (A B : ι → ℝ[X]) (ν : ι → ℝ)
    (Z f M : ℝ → ℝ) (nz : ∃ i ∈ s, A i ≠ 0 ∨ B i ≠ 0)
    (unit : ∀ i ∈ s, 0 ≤ ν i ∧ ν i < 1)
    (inj : Set.InjOn ν (s : Set ι))
    (eq : ∀ t, M t * f t = series s A ν Z t + t * series s B ν Z t) :
    Trace.Expansion Z f := by
  classical
  let size := fun i => (shift (A i)).natDegree + (shift (B i)).natDegree
  let N := s.sup size + 1
  have bounds : ∀ i ∈ s, (shift (A i)).natDegree < N ∧ (shift (B i)).natDegree < N := by
    intro i hi
    have le : size i ≤ s.sup size := Finset.le_sup hi
    unfold N
    unfold size at le ⊢
    omega
  refine ⟨ι × ℕ,s ×ˢ Finset.range N,(fun p => (shift (A p.1)).coeff p.2),
    (fun p => (shift (B p.1)).coeff p.2),(fun p => ν p.1),Prod.snd,M,?_,?_,?_,?_⟩
  · obtain ⟨i,hi,h|h⟩ := nz
    · obtain ⟨j,hj,hc⟩ := seen (A i) (bounds i hi).1 h
      exact ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,Or.inl hc⟩
    · obtain ⟨j,hj,hc⟩ := seen (B i) (bounds i hi).2 h
      exact ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,Or.inr hc⟩
  · exact fun _ h => unit _ (Finset.mem_product.mp h).1
  · intro p hp q hq h
    exact Prod.ext (inj (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1
      (congrArg Prod.fst h)) (congrArg (@Prod.snd ℝ ℕ) h)
  · intro t
    rw [eq]
    unfold series
    rw [Finset.mul_sum, ← Finset.sum_add_distrib,Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [expand (A i) (bounds i hi).1, expand (B i) (bounds i hi).2,
      Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    dsimp
    ring

def weight (k : ℕ) : ℝ[X] := 1 - X^(k*2)

lemma weight_ne {k : ℕ} (hk : 0 < k) : weight k ≠ 0 := by
  intro h
  have e := congrArg (eval (0:ℝ)) h
  simp [weight,zero_pow (show k*2 ≠ 0 by omega)] at e

theorem signal_expansion {ι : Type} {k : ℕ} (hk : 0 < k)
    (s : Finset ι) (A B : ι → ℝ[X]) (ν : ι → ℝ)
    (Z : ℝ → ℝ) (pos : ∀ t, 0 < Graph.D k (Z t))
    (nz : ∃ i ∈ s, A i ≠ 0 ∨ B i ≠ 0)
    (unit : ∀ i ∈ s, 0 ≤ ν i ∧ ν i < 1)
    (inj : Set.InjOn ν (s : Set ι)) :
    Trace.Expansion Z (Graph.signal k Z (series s A ν Z) (series s B ν Z)) := by
  refine polynomial_expansion s A (fun i => weight k * B i) ν Z _ (fun t => Graph.D k (Z t))
    ?_ unit inj ?_
  · obtain ⟨i,hi,h⟩ := nz
    exact ⟨i,hi,h.imp_right (mul_ne_zero (weight_ne hk))⟩
  · intro t
    have aux : series s (fun i => weight k * B i) ν Z t = Graph.D k (Z t)*series s B ν Z t := by
      unfold series
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [weight,Graph.D,pow_mul,mul_assoc]
    rw [aux]
    unfold Graph.signal
    rw [mul_add,mul_div_cancel₀ _ (pos t).ne']
    ring
end Restriction

namespace Restriction
open Polynomial Set

lemma analytic_eval {Z : ℝ → ℝ} (p : ℝ[X]) {x : ℝ} (h : AnalyticAt ℝ Z x) :
    AnalyticAt ℝ (fun t => p.eval (Z t)) x := by
  simp_rw [eval_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ (f := fun i t => p.coeff i * Z t ^ i)
    (fun i _ => analyticAt_const.mul (h.pow i))

theorem analytic_series {ι : Type} (s : Finset ι) (P : ι → ℝ[X]) (ν : ι → ℝ)
    {Z : ℝ → ℝ} (hz : AnalyticOnNhd ℝ Z univ) :
    AnalyticOnNhd ℝ (series s P ν Z) univ := by
  intro t ht
  apply Finset.analyticAt_fun_sum s (f := fun i x => (P i).eval (Z x) * Real.exp (-(ν i*x)))
  intro i _
  exact (analytic_eval (P i) (hz t ht)).mul
    (((analyticAt_const (v := ν i)).mul analyticAt_id).neg.rexp)

end Restriction
end
end

/-! ## Grouping -/
section
noncomputable section
namespace Restriction
open Polynomial Set Filter Topology
variable {k l : ℕ}

def side (m : Mon k l) : Bool := decide (hidden m)
def block (c : Mon k l → ℝ) (s : Bool) (a : Digits (k+2) l) : ℝ[X] :=
  ∑ m : Mon k l, if side m = s ∧ digit m = a then C (c m) * X^graphPower m else 0

lemma recover (hk : 2 ≤ k) (c : Mon k l → ℝ) (m : Mon k l) :
    (block c (side m) (digit m)).coeff (graphPower m) = c m := by
  unfold block
  rw [finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro j _ hj
    by_cases h : side j = side m ∧ digit j = digit m
    · have hiff : hidden j ↔ hidden m := by simpa [side] using h.1
      have ne : graphPower m ≠ graphPower j := fun e => hj (distinct hk hiff h.2 e.symm)
      rw [ite_eq_left h,coeff_C_mul_X_pow,ite_eq_right ne]
    · rw [ite_eq_right h,coeff_zero]
  · simp

lemma nonempty_blocks (hk : 2 ≤ k) {c : Mon k l → ℝ} (hc : c ≠ 0) :
    ∃ a ∈ (Finset.univ : Finset (Digits (k+2) l)),
      block c false a ≠ 0 ∨ block c true a ≠ 0 := by
  by_contra! h
  apply hc
  funext m
  have hb : block c (side m) (digit m) = 0 := by
    cases side m
    · exact (h _ (Finset.mem_univ _)).1
    · exact (h _ (Finset.mem_univ _)).2
  rw [← recover hk c m,hb,coeff_zero]
  rfl

def monValue (m : Mon k l) (x y : ℝ) (z : Fin l → ℝ) :=
  x ^ xp m * y ^ remY m * ∏ i : Fin l, z i ^ (digit m i).val

def part (c : Mon k l → ℝ) (s : Bool) (x y : ℝ) (z : Fin l → ℝ) :=
  ∑ m : Mon k l, if side m = s then c m * monValue m x y z else 0

def extra (k l : ℕ) (t : ℝ) : Fin l → ℝ :=
  fun i => Real.exp (-(lambda (k+2) i*t))

def onGraph (c : Mon k l → ℝ) (s : Bool) (Z : ℝ → ℝ) (t : ℝ) :=
  part c s (Z t ^ k) (Z t) (extra k l t)

lemma onGraph_eq (c : Mon k l → ℝ) (s : Bool) (Z : ℝ → ℝ) :
    onGraph c s Z = series Finset.univ (block c s) rate Z := by
  funext t
  unfold onGraph part series block
  simp only [eval_finsetSum,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Digits (k+2) l)))]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_eq_single (digit m)]
  · by_cases h : side m = s
    · simp only [h, true_and, ite_true,eval_mul,eval_C,eval_pow,eval_X]
      unfold monValue extra graphPower
      rw [extra_product,pow_add,pow_mul]
      ring
    · simp [h]
  · intro a _ ne
    simp [Ne.symm ne]
  · simp

lemma graph_analytic (c : Mon k l → ℝ) (s : Bool) {Z : ℝ → ℝ}
    (az : AnalyticOnNhd ℝ Z univ) : AnalyticOnNhd ℝ (onGraph c s Z) univ := by
  rw [onGraph_eq]
  exact analytic_series _ _ _ az

/-- All directions in the full polynomial coefficient space have a
    finite nontrivial expansion. No independence premise is supplied. -/
theorem full_expansion (hk : 2 ≤ k) {c : Mon k l → ℝ} (hc : c ≠ 0)
    {Z : ℝ → ℝ} (pos : ∀ t, 0 < Graph.D k (Z t)) :
    Trace.Expansion Z (Graph.signal k Z (onGraph c false Z) (onGraph c true Z)) := by
  rw [onGraph_eq,onGraph_eq]
  apply signal_expansion (by omega) _ _ _ _ _ pos (nonempty_blocks hk hc)
  · exact fun a _ => rate_unit (by omega) a
  · exact (rate_inj (by omega)).injOn

def decode (k l : ℕ) (c : Endpoint.Dir (dim k l)) (m : Mon k l) :=
  c ((idx k l).symm m)

theorem decode_ne (k l : ℕ) {c : Endpoint.Dir (dim k l)}
    (hc : c ∈ Endpoint.sphere (dim k l)) : decode k l c ≠ 0 := by
  intro e
  have zero : c = 0 := by
    funext j
    simpa [decode] using congrFun e (idx k l j)
  change ‖c‖ = 1 at hc
  simp [zero] at hc

end Restriction
end
end

/-! ## Chart -/
section
noncomputable section
namespace ScalarClock
open Filter Set Topology FormalMultilinearSeries
open scoped NNReal ENNReal

def coeff (n j : ℕ) : ℝ := ((n*j:ℕ)+1 : ℝ)⁻¹
def time (n : ℕ) (x : ℝ) := ∑' j : ℕ, coeff n j * x^(n*j+1)

lemma in_ball {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : ‖x‖ < 1) : ‖x^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hx hn.ne'

theorem analytic {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : ‖x‖ < 1) :
    AnalyticAt ℝ (time n) x := by
  let p := ofScalars ℝ (coeff n)
  have hr : 1 ≤ p.radius := by
    have le := p.le_radius_of_bound 1 (r := 1) (by
      intro j
      simp only [p,ofScalars_norm, NNReal.coe_one,one_pow,mul_one,coeff,Real.norm_eq_abs]
      have h : (1:ℝ) ≤ ((n*j:ℕ):ℝ)+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h))]
      exact inv_le_one_of_one_le₀ h)
    simpa using le
  have ap : AnalyticAt ℝ p.sum (x^n) := by
    apply (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).analyticAt_of_mem
    rw [Metric.mem_eball,edist_dist,dist_zero_right]
    exact (ENNReal.ofReal_lt_one.mpr (in_ball hn hx)).trans_le hr
  have eq : time n = fun y : ℝ => p.sum (y ^ n) * y := by
    funext y
    change time n y = ofScalarsSum (coeff n) (y^n) * y
    rw [ofScalars_sum_eq,← tsum_mul_right]
    apply tsum_congr
    intro j
    rw [smul_eq_mul,pow_succ,pow_mul,mul_assoc]
  rw [eq]
  exact (ap.comp (f := fun y : ℝ => y^n) (analyticAt_id.pow n)).mul analyticAt_id

theorem derivative {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : ‖x‖ < 1) :
    HasDerivAt (time n) ((1-x^n)⁻¹) x := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx
  have rp := (norm_nonneg _).trans_lt hxr
  have rn := pow_lt_one₀ rp.le hr hn.ne'
  rw [← tsum_geometric_of_norm_lt_one (in_ball hn hx)]
  apply hasDerivAt_tsum_of_isPreconnected
    (g := fun j y => coeff n j * y^(n*j+1)) (g' := fun j y => (y^n)^j)
    (summable_geometric_of_lt_one (pow_nonneg rp.le n) rn)
    (Metric.isOpen_ball (x := (0:ℝ)) (ε := r)) (convex_ball _ _).isPreconnected
    _ _ (Metric.mem_ball_self rp) _ (by rwa [Metric.mem_ball,dist_zero_right])
  · intro j y _
    convert ((hasDerivAt_id' y).pow (n*j+1)).const_mul (coeff n j) using 1

    rw [← pow_mul]
    simp only [coeff,Nat.cast_succ,Nat.add_sub_cancel,mul_one]
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  · intro j y hy
    rw [Metric.mem_ball,dist_zero_right] at hy
    rw [norm_pow,norm_pow]
    exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) n)
      (pow_le_pow_left₀ (norm_nonneg _) hy.le n) j
  · simp

theorem inverse_analytic {n : ℕ} (hn : 0 < n) {Z : ℝ → ℝ}
    (small : ∀ t, ‖Z t‖ < 1) (dz : ∀ t, HasDerivAt Z (1-Z t ^ n) t)
    (z0 : Z 0 = 0) : AnalyticOnNhd ℝ Z univ := by
  have pos : ∀ t, 0 < 1-Z t ^ n := fun t =>
    sub_pos.mpr ((le_abs_self _).trans_lt (in_ball hn (small t)))
  have d : ∀ t, HasDerivAt (fun x => time n (Z x) - x) 0 t := by
    intro t
    have a := ((derivative hn (small t)).comp t (dz t)).sub (hasDerivAt_id' t)
    rw [inv_mul_cancel₀ (pos t).ne',sub_self] at a
    exact a
  have eq : ∀ t, time n (Z t) = t := by
    intro t
    have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
    simpa [z0,time,sub_eq_zero] using h
  intro t _
  have an := analytic hn (small t)
  have he := ((derivative hn (small t)).hasFDerivAt_equiv (inv_ne_zero (pos t).ne')).fderiv
  have h := an.hasStrictFDerivAt
  rw [he] at h
  let e := h.toOpenPartialHomeomorph (time n)
  have mem : Z t ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have ae : AnalyticAt ℝ e.symm (time n (Z t)) := e.analyticAt_symm' mem an he
  rw [eq] at ae
  apply ae.congr
  filter_upwards [(dz t).continuousAt.eventually (e.open_source.mem_nhds mem)] with y hy
  have h' : e.symm (time n (Z y)) = Z y := e.left_inv hy
  rwa [eq] at h'

end ScalarClock
end
end

/-! ## Tube -/
section
noncomputable section
namespace Tube
open Metric Set Filter Topology
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : E → E} {S : ℝ} {K : ℝ≥0}

def Path (F : E → E) (S : ℝ) (x : E) (u : ℝ → E) :=
  u 0 = x ∧ Continuous u ∧ ∀ t ∈ Icc (-S) S, HasDerivAt u (F (u t)) t

lemma trunc (hF : ContDiff ℝ 1 F) (R : ℝ) (hR : 0 < R) :
    ∃ (G : E → E) (L : ℝ≥0) (C : ℝ), LipschitzWith L G ∧ (∀ x, ‖G x‖ ≤ C) ∧
      ∀ x, ‖x‖ ≤ R → G x = F x := by
  let b : ContDiffBump (0 : E) := ⟨R,R+1,hR,by linarith⟩
  let G := fun x => b x • F x
  have smooth : ContDiff ℝ 1 G := b.contDiff.smul hF
  have supp : HasCompactSupport G := b.hasCompactSupport.smul_right
  obtain ⟨L,hL⟩ := smooth.lipschitzWith_of_hasCompactSupport supp one_ne_zero
  obtain ⟨C,hC⟩ := supp.exists_bound_of_continuous smooth.continuous
  refine ⟨G,L,C,hL,hC,?_⟩
  intro x hx
  have e := b.one_of_mem_closedBall (x := x) (by rwa [mem_closedBall,dist_zero_right])
  simp [G,e]

lemma picard (hs : 0 < S) (lip : LipschitzWith K F)
    {C : ℝ} (bound : ∀ x, ‖F x‖ ≤ C) (x : E) :
    ∃ u, Path F S x u := by
  let A := S+1
  have ha : 0 < A := by unfold A; linarith
  have hc : 0 ≤ C := (norm_nonneg _).trans (bound x)
  let t₀ : Icc (-A) A := ⟨0,by constructor <;> linarith⟩
  have pl : IsPicardLindelof (fun _ => F) t₀ x ⟨C*A,mul_nonneg hc ha.le⟩ 0 ⟨C,hc⟩ K := by
    refine ⟨
      fun _ _ => lip.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ z _ => bound z,?_⟩
    simp [t₀]
    exact le_rfl
  obtain ⟨u,u0,du⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change u 0 = x at u0
  let B := fun t => max (-A) (min A t)
  have bc : Continuous B := continuous_const.max (continuous_const.min continuous_id)
  have bu : ∀ t, B t ∈ Icc (-A) A := fun _ =>
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have eq : ∀ t ∈ Icc (-A) A, B t = t := fun t h =>
    by unfold B; rw [min_eq_right h.2, max_eq_right h.1]
  have cu : ContinuousOn u (Icc (-A) A) := fun t ht => (du t ht).continuousWithinAt
  refine ⟨u ∘ B, ?_, cu.comp_continuous bc bu, ?_⟩
  · rw [Function.comp_apply,eq 0 ⟨by linarith,ha.le⟩,u0]
  intro t ht
  have h : Icc (-A) A ∈ 𝓝 t :=
    Icc_mem_nhds (by unfold A; linarith [ht.1]) (by unfold A; linarith [ht.2])
  have e : u ∘ B =ᶠ[𝓝 t] u := by
    filter_upwards [h] with y hy
    exact congrArg u (eq y hy)
  rw [e.eq_of_nhds]
  exact ((du t (mem_of_mem_nhds h)).hasDerivAt h).congr_of_eventuallyEq e

omit [FiniteDimensional ℝ E] in
lemma forward (hs : 0 < S) (lip : LipschitzWith K F) {x y : E} {u v : ℝ → E}
    (hu : Path F S x u) (hv : Path F S y v) {t : ℝ} (ht : t ∈ Icc 0 S) :
    dist (u t) (v t) ≤ dist x y * Real.exp (K*S) := by
  have incl : ∀ t ∈ Ico 0 S, t ∈ Icc (-S) S :=
    fun t h => ⟨by linarith [h.1],h.2.le⟩
  have est := dist_le_of_trajectories_ODE (v := fun _ => F)
    (a := 0) (b := S) (δ := dist x y) (fun _ => lip)
    hu.2.1.continuousOn (fun s h => (hu.2.2 s (incl s h)).hasDerivWithinAt)
    hv.2.1.continuousOn (fun s h => (hv.2.2 s (incl s h)).hasDerivWithinAt)
    (by rw [hu.1,hv.1]) t ht
  rw [sub_zero] at est
  exact est.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) dist_nonneg)

omit [FiniteDimensional ℝ E] in
lemma reverse {x : E} {u : ℝ → E} (hu : Path F S x u) :
    Path (fun z => -F z) S x (fun t => u (-t)) := by
  refine ⟨by simpa using hu.1,hu.2.1.comp continuous_neg,?_⟩
  intro t ht
  have h : -t ∈ Icc (-S) S := ⟨neg_le_neg ht.2,by linarith [ht.1]⟩
  simpa [Function.comp_def] using (hu.2.2 (-t) h).scomp t (hasDerivAt_id' t).neg

omit [FiniteDimensional ℝ E] in
theorem stability (hs : 0 < S) (lip : LipschitzWith K F) {x y : E} {u v : ℝ → E}
    (hu : Path F S x u) (hv : Path F S y v) {t : ℝ} (ht : t ∈ Icc (-S) S) :
    dist (u t) (v t) ≤ dist x y * Real.exp (K*S) := by
  rcases le_total 0 t with hp|hn
  · exact forward hs lip hu hv ⟨hp,ht.2⟩
  · simpa only [neg_neg] using forward hs lip.neg (reverse hu) (reverse hv)
      (t := -t) ⟨neg_nonneg.mpr hn,by linarith [ht.1]⟩

lemma unique (hs : 0 < S) (hF : ContDiff ℝ 1 F) {x : E} {u v : ℝ → E}
    (hu : Path F S x u) (hv : Path F S x v) :
    EqOn u v (Icc (-S) S) := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := -S) (b := S)).exists_bound_of_continuousOn hu.2.1.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -S) (b := S)).exists_bound_of_continuousOn hv.2.1.continuousOn
  obtain ⟨G,L,_,hl,_,eq⟩ := trunc hF (max 1 (max A B)) (zero_lt_one.trans_le (le_max_left _ _))
  have ug : Path G S x u := by
    refine ⟨hu.1,hu.2.1,fun t ht => ?_⟩
    rw [eq _ ((hA t ht).trans ((le_max_left A B).trans (le_max_right _ _)))]
    exact hu.2.2 t ht
  have vg : Path G S x v := by
    refine ⟨hv.1,hv.2.1,fun t ht => ?_⟩
    rw [eq _ ((hB t ht).trans ((le_max_right A B).trans (le_max_right _ _)))]
    exact hv.2.2 t ht
  intro t ht
  have h := stability hs hl ug vg ht
  rw [dist_self,zero_mul] at h
  exact dist_le_zero.mp h

open Classical in
def flow (F : E → E) (S : ℝ) (x : E) :=
  if h : ∃ u, Path F S x u then h.choose else fun _ => x

omit [FiniteDimensional ℝ E] in
lemma flow_spec {x : E} (h : ∃ u, Path F S x u) : Path F S x (flow F S x) := by
  rw [flow,dite_eq_left h]
  exact h.choose_spec

/-- A reference solution on a compact interval gives both nearby existence
    and a common modulus for variation with the initial state. -/
theorem tube (hs : 0 < S) (hF : ContDiff ℝ 1 F) {x : E} {u : ℝ → E}
    (hu : Path F S x u) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, Path F S y (flow F S y) ∧
      ∀ t ∈ Icc (-S) S, dist (flow F S y t) (u t) ≤ dist y x * B := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := -S) (b := S)).exists_bound_of_continuousOn hu.2.1.continuousOn
  have ha := (norm_nonneg _).trans (hA 0 ⟨by linarith,hs.le⟩)
  obtain ⟨G,L,C,lip,hc,eq⟩ := trunc hF (A+1) (by linarith)
  have ug : Path G S x u := by
    refine ⟨hu.1,hu.2.1,fun t ht => ?_⟩
    rw [eq _ (by linarith [hA t ht])]
    exact hu.2.2 t ht
  let B := Real.exp (L*S)
  have hp : 0 < B := Real.exp_pos _
  refine ⟨B,hp,?_⟩
  filter_upwards [ball_mem_nhds x (one_div_pos.mpr hp)] with y hy
  have small := (lt_div_iff₀ hp).mp (mem_ball.mp hy)
  obtain ⟨v,hv⟩ := picard hs lip hc y
  have bound : ∀ t ∈ Icc (-S) S, dist (v t) (u t) ≤ dist y x * B :=
    fun t ht => stability hs lip hv ug ht
  have valid : Path F S y v := by
    refine ⟨hv.1,hv.2.1,fun t ht => ?_⟩
    have hh : ‖v t‖ ≤ A+1 := by
      have hh := dist_triangle (v t) (u t) 0
      rw [dist_zero_right,dist_zero_right] at hh
      linarith only [hh,hA t ht,bound t ht,small]
    rw [← eq _ hh]
    exact hv.2.2 t ht
  have spec := flow_spec (show ∃ w, Path F S y w from ⟨v,valid⟩)
  refine ⟨spec,fun t ht => ?_⟩
  rw [unique hs hF spec valid ht]
  exact bound t ht

theorem joint (hs : 0 < S) (hF : ContDiff ℝ 1 F) {x : E} {u : ℝ → E}
    (hu : Path F S x u) {t : ℝ} (ht : t ∈ Ioo (-S) S) :
    ContinuousAt (fun z : E × ℝ => flow F S z.1 z.2) (x,t) := by
  obtain ⟨B,hp,h⟩ := tube hs hF hu
  have htube : ∀ᶠ z : E × ℝ in 𝓝 (x,t), Path F S z.1 (flow F S z.1) ∧
      ∀ s ∈ Icc (-S) S, dist (flow F S z.1 s) (u s) ≤ dist z.1 x * B :=
    (show Tendsto Prod.fst (𝓝 (x,t)) (𝓝 x) from continuousAt_fst).eventually h
  have htime : ∀ᶠ z : E × ℝ in 𝓝 (x,t), z.2 ∈ Icc (-S) S :=
    continuousAt_snd.eventually (Icc_mem_nhds ht.1 ht.2)
  have spec := flow_spec (show ∃ w, Path F S x w from ⟨u,hu⟩)
  change Tendsto _ _ (𝓝 (flow F S x t))
  rw [unique hs hF spec hu (Ioo_subset_Icc_self ht),Metric.tendsto_nhds]
  intro ε he
  have small : ∀ᶠ z : E × ℝ in 𝓝 (x,t), dist z.1 x < (ε/2)/B :=
    continuousAt_fst.eventually (ball_mem_nhds _ (div_pos (half_pos he) hp))
  have near : ∀ᶠ z : E × ℝ in 𝓝 (x,t), dist (u z.2) (u t) < ε/2 :=
    (hu.2.1.comp continuous_snd).continuousAt.eventually (ball_mem_nhds _ (half_pos he))
  filter_upwards [htube,htime,small,near] with z h1 h2 h3 h4
  exact (dist_triangle (flow F S z.1 z.2) (u z.2) (u t)).trans_lt
    (by linarith only [h1.2 z.2 h2,(lt_div_iff₀ hp).mp h3,h4])

end Tube
end
end

/-! ## Construction -/
section
noncomputable section
namespace ScalarClock
open Filter Set Topology Graph
open scoped NNReal

theorem global_trajectory {G : ℝ → ℝ} {K : ℝ≥0} {C : ℝ}
    (lip : LipschitzWith K G) (bound : ∀ x, ‖G x‖ ≤ C) :
    ∃ Z : ℝ → ℝ, Z 0 = 0 ∧ ∀ t, HasDerivAt Z (G (Z t)) t := by
  let sol := fun t => Tube.flow G (|t|+1) 0
  have spec : ∀ t : ℝ, Tube.Path G (|t|+1) 0 (sol t) :=
    fun t => Tube.flow_spec (Tube.picard (by positivity) lip bound 0)
  let Z := fun t => sol t t
  refine ⟨Z,(spec 0).1,?_⟩
  intro t
  have e : Z =ᶠ[𝓝 t] sol t := by
    filter_upwards [Icc_mem_nhds (show -(|t|+1) < t by linarith [neg_abs_le t])
      (show t < |t|+1 by linarith [le_abs_self t])] with s hs
    let A := min (|s|+1) (|t|+1)
    have ap : 0 < A := lt_min (by positivity) (by positivity)
    have short : ∀ u : ℝ, A ≤ |u|+1 → Tube.Path G A 0 (sol u) := by
      intro u le
      exact ⟨(spec u).1,(spec u).2.1,fun v hv =>
        (spec u).2.2 v ⟨(neg_le_neg le).trans hv.1,hv.2.trans le⟩⟩
    have sa : |s| ≤ A := le_min (by linarith) (abs_le.mpr hs)
    have h := Tube.stability ap lip (short s (min_le_left _ _)) (short t (min_le_right _ _))
      (abs_le.mp sa)
    rw [dist_self,zero_mul] at h
    exact dist_le_zero.mp h
  exact ((spec t).2.2 t (abs_le.mp (by linarith))).congr_of_eventuallyEq e

theorem build {k : ℕ} (hk : 0 < k) :
    ∃ Z : ℝ → ℝ, Z 0 = 0 ∧ (∀ t, HasDerivAt Z (D k (Z t)) t) ∧
      (∀ t, 0 < D k (Z t)) ∧ (∀ t, 0 ≤ t → Z t ∈ Icc 0 1) ∧
      AnalyticOnNhd ℝ Z univ := by
  have smooth : ContDiff ℝ 1 (D k) := contDiff_const.sub ((contDiff_id.pow k).pow 2)
  obtain ⟨G,L,C,lip,hc,eq⟩ := Tube.trunc smooth 1 one_pos
  obtain ⟨Z,h0,dz⟩ := global_trajectory lip hc
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun t => (dz t).continuousAt
  have small : ∀ t, ‖Z t‖ < 1 := by
    intro t
    apply lt_of_not_ge
    intro h
    obtain ⟨s,hs⟩ := intermediate_value_univ 0 t cz.norm
      (show (1:ℝ) ∈ Icc ‖Z 0‖ ‖Z t‖ from ⟨by simp [h0],h⟩)
    change ‖Z s‖ = 1 at hs
    have z : G (Z s) = 0 := by
      rw [eq _ hs.le,D,← pow_mul,Nat.mul_comm,pow_mul]
      have hsq : Z s ^ 2 = 1 := by
        rw [← sq_abs,← Real.norm_eq_abs,hs,one_pow]
      rw [hsq,one_pow,sub_self]
    have same : Z = (fun _ => Z s) :=
      ODE_solution_unique_univ (v := fun _ => G) (s := fun _ => univ) (t₀ := s)
        (fun _ => lip.lipschitzOnWith) (fun u => ⟨dz u,mem_univ _⟩)
        (fun u => ⟨by change HasDerivAt (fun _ => Z s) (G (Z s)) u; rw [z]; exact hasDerivAt_const _ _,mem_univ _⟩) rfl
    have su : Z s = 0 := (congrFun same 0).symm.trans h0
    simp [su] at hs
  have deriv : ∀ t, HasDerivAt Z (D k (Z t)) t := fun t => by
    rw [← eq _ (small t).le]
    exact dz t
  have hpos : ∀ t, 0 < D k (Z t) := by
    intro t
    unfold D
    rw [← pow_mul]
    exact sub_pos.mpr ((le_abs_self _).trans_lt (in_ball (show 0 < k*2 by omega) (small t)))
  refine ⟨Z,h0,deriv,hpos,?_,inverse_analytic (n := k*2) (by omega) small
    (fun t => by rw [pow_mul]; exact deriv t) h0⟩
  intro t ht
  have le := Trace.increasing (g := fun s => D k (Z s)) (fun s _ =>
    ⟨deriv s,(hpos s).le⟩) le_rfl ht
  rw [h0] at le
  exact ⟨le,(le_abs_self _).trans (small t).le⟩
end ScalarClock

end

noncomputable section
namespace Witness
open Graph Restriction Endpoint Filter Set Topology

abbrev Param (k l : ℕ) := ℝ × Dir (dim k l)
abbrev State (k l : ℕ) := Param k l × ℝ × ℝ × ℝ
variable {k l : ℕ}

def init (w : ℝ) (p : Param k l) : State k l :=
  ((p.1, if w = 0 then 0 else p.2),0,0,0)

def right (w : ℝ) (s : State k l) : State k l :=
  let a := s.1.1
  let c := decode k l s.1.2
  let t := s.2.1
  let y := s.2.2.1
  let u := s.2.2.2
  let x := y^k+a*u
  let z := extra k l t
  (0, 1, D k y + a^2*u^2, 1-x^2 - 2*q k y*x*u +
    w*(part c false x y z + u * part c true x y z))

lemma init_cont (w : ℝ) : Continuous (init (k:=k) (l:=l) w) := by
  unfold init
  by_cases hw : w = 0
  · simp only [hw,ite_true]; fun_prop
  · simp only [hw,ite_false]; fun_prop

lemma smooth_part (e : Bool) :
    ContDiff ℝ 1 (fun s : State k l =>
      part (decode k l s.1.2) e (s.2.2.1^k+s.1.1*s.2.2.2) s.2.2.1 (extra k l s.2.1)) := by
  have h : ContDiff ℝ 1 (fun s : State k l => s) := contDiff_id
  have y := h.snd.snd.fst
  have x := (y.pow k).add (h.fst.fst.mul h.snd.snd.snd)
  apply ContDiff.sum
  intro m _
  by_cases he : side m = e
  · simp only [ite_eq_left he,monValue,decode,extra]
    refine ContDiff.mul ((contDiff_apply ℝ (fun _ => ℝ) ((idx k l).symm m)).comp h.fst.snd) ?_
    refine ContDiff.mul (((x.pow _).mul (y.pow _))) ?_
    apply contDiff_prod
    intro i _
    exact (((contDiff_const.mul h.snd.fst).neg).exp).pow _
  · simp only [ite_eq_right he]; exact contDiff_const

lemma smooth (k l : ℕ) (w : ℝ) : ContDiff ℝ 1 (right (k:=k) (l:=l) w) := by
  have h := smooth_part (k:=k) (l:=l) false
  have g := smooth_part (k:=k) (l:=l) true
  unfold right
  dsimp only [D,q]
  have s : ContDiff ℝ 1 (fun s : State k l => s) := contDiff_id
  have y := s.snd.snd.fst
  have u := s.snd.snd.snd
  have a := s.fst.fst
  have x := (y.pow k).add (a.mul u)
  exact contDiff_const.prodMk (contDiff_const.prodMk
    ((((contDiff_const.sub ((y.pow k).pow 2)).add ((a.pow 2).mul (u.pow 2)))).prodMk
    (((contDiff_const.sub (x.pow 2)).sub
      (((contDiff_const.mul (contDiff_const.mul (y.pow (k-1)))).mul x).mul u)).add
        (contDiff_const.mul (h.add (u.mul g))))))

lemma linear_path (A B : ℝ → ℝ) (ha : Continuous A) (hb : Continuous B) :
    ∃ U : ℝ → ℝ, U 0 = 0 ∧ ∀ t, HasDerivAt U (A t + B t * U t) t := by
  let f := fun t => Real.exp (-prim B t) * A t
  have hf : Continuous f := (prim_cont hb).neg.rexp.mul ha
  refine ⟨fun t => Real.exp (prim B t) * prim f t,by simp [prim_zero],?_⟩
  intro t
  convert (prim_deriv hb t).exp.mul (prim_deriv hf t) using 1
  unfold f
  have e : Real.exp (prim B t) * Real.exp (-prim B t) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  linear_combination -A t * e

end Witness

end

noncomputable section
namespace Witness
open Graph Restriction Endpoint Filter Set Topology

structure Base (k : ℕ) (Z : ℝ → ℝ) : Prop where
  start : Z 0 = 0
  deriv : ∀ t, HasDerivAt Z (D k (Z t)) t
  positive : ∀ t, 0 < D k (Z t)
  bounds : ∀ t, 0 ≤ t → Z t ∈ Icc 0 1
  analytic : AnalyticOnNhd ℝ Z univ

variable {k l : ℕ} {S T : ℝ} {Z : ℝ → ℝ}

def orbit (S : ℝ) (p : Param k l) (w : ℝ) := Tube.flow (right w) S (init w p)
def Good (S : ℝ) (p : Param k l) (w : ℝ) :=
  Tube.Path (right w) S (init w p) (orbit S p w)
def Y (S : ℝ) (Z : ℝ → ℝ) (p : Param k l) (w t : ℝ) :=
  if p.1 = 0 then Z t else (orbit S p w t).2.2.1
def U (S : ℝ) (p : Param k l) (w t : ℝ) := (orbit S p w t).2.2.2
def base (S T : ℝ) (Z : ℝ → ℝ) (k l : ℕ) (a : ℝ) :=
  Y S Z ((a,0) : Param k l) 0 T

lemma reference (h : Base k Z) (c : Dir (dim k l)) (w : ℝ) :
    ∃ V : ℝ → ℝ, V 0 = 0 ∧ (∀ t, HasDerivAt V
      (D k (Z t) - 2*q k (Z t)*Z t^k*V t +
      w*(onGraph (decode k l c) false Z t + V t * onGraph (decode k l c) true Z t)) t) ∧
      ∀ S, Tube.Path (right w) S (init w ((0,c) : Param k l))
        (fun t => ((init w ((0,c) : Param k l)).1,t,Z t,V t)) := by
  let g := onGraph (decode k l c) false Z
  let b := onGraph (decode k l c) true Z
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun t => (h.deriv t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (graph_analytic _ false h.analytic t (mem_univ t)).continuousAt
  have cb : Continuous b := continuous_iff_continuousAt.mpr fun t =>
    (graph_analytic _ true h.analytic t (mem_univ t)).continuousAt
  let A := fun t => D k (Z t) + w*g t
  let B := fun t => -2*q k (Z t)*Z t^k + w*b t
  have ca : Continuous A := ((contD k).comp cz).add (continuous_const.mul cg)
  have cB : Continuous B := by unfold B q; fun_prop
  obtain ⟨V,h0,dv⟩ := linear_path A B ca cB
  have ode : ∀ t, HasDerivAt V (D k (Z t) - 2*q k (Z t)*Z t^k*V t +
      w*(g t + V t * b t)) t := by
    intro t
    convert dv t using 1
    unfold A B
    ring
  refine ⟨V,h0,ode,?_⟩
  intro S
  refine ⟨by simp [init,h.start,h0],?_,?_⟩
  · have cv : Continuous V := continuous_iff_continuousAt.mpr fun t => (dv t).continuousAt
    fun_prop
  · intro t _
    have d := (hasDerivAt_const t (init w ((0,c) : Param k l)).1).prodMk
      ((hasDerivAt_id' t).prodMk ((h.deriv t).prodMk (ode t)))
    convert d using 1
    by_cases hw : w = 0 <;> simp [right,init,hw,D,g,b,onGraph]

lemma local_exists (h : Base k Z) (hs : 0 < S) (c : Dir (dim k l)) (w : ℝ) :
    ∀ᶠ p in 𝓝 ((0,c) : Param k l), Good S p w := by
  obtain ⟨V,_,_,hp⟩ := reference h c w
  obtain ⟨B,hB,he⟩ := Tube.tube hs (smooth k l w) (hp S)
  have tc : Tendsto (init (k:=k) (l:=l) w) (𝓝 (0,c)) (𝓝 (init w ((0,c) : Param k l))) :=
    (init_cont w).continuousAt
  exact (tc.eventually he).mono (fun _ hx => hx.1)

lemma joint (h : Base k Z) (hs : 0 < S) (c : Dir (dim k l)) (w : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (-S) S) :
    ContinuousAt (fun z : Param k l × ℝ => orbit S z.1 w z.2) ((0,c),t) := by
  obtain ⟨V,_,_,hp⟩ := reference h c w
  have hc : ContinuousAt (fun z : Param k l × ℝ => (init w z.1,z.2)) ((0,c),t) :=
    ((init_cont w).comp continuous_fst).continuousAt.prodMk continuousAt_snd
  exact (Tube.joint hs (smooth k l w) (hp S) ht).comp (f := fun z : Param k l × ℝ => (init w z.1,z.2)) hc

lemma eq_y (h : Base k Z) (hs : 0 < S) (p : Param k l) (w : ℝ)
    {t : ℝ} (ht : t ∈ Icc (-S) S) : Y S Z p w t = (orbit S p w t).2.2.1 := by
  obtain ⟨a,c⟩ := p
  by_cases ha : a = 0
  · subst a
    obtain ⟨V,_,_,hp⟩ := reference h c w
    have eq := Tube.unique hs (smooth k l w) (hp S) (Tube.flow_spec ⟨_,hp S⟩) ht
    simpa [Y,orbit] using congrArg (fun z : State k l => z.2.2.1) eq
  · simp [Y,ha]

end Witness

namespace Witness
open Graph Restriction Endpoint Filter Set Topology
variable {k l : ℕ} {S T : ℝ} {Z : ℝ → ℝ}

lemma constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hs : 0 < S) (df : ∀ t ∈ Icc (-S) S, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Ioo (-S) S) : f t = f 0 := by
  apply (convex_Ioo (-S) S).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun s h => (df s (Ioo_subset_Icc_self h)).differentiableAt.differentiableWithinAt) _ ht
    ⟨neg_lt_zero.mpr hs,hs⟩
  intro s h
  rw [fderivWithin_of_isOpen isOpen_Ioo h,(df s (Ioo_subset_Icc_self h)).hasFDerivAt.fderiv]
  ext
  simp

lemma parameters {p : Param k l} {w : ℝ} (hs : 0 < S) (h : Good S p w)
    {t : ℝ} (ht : t ∈ Ioo (-S) S) :
    (orbit S p w t).1 = (init w p).1 ∧ (orbit S p w t).2.1 = t := by
  have a : ∀ x ∈ Icc (-S) S, HasDerivAt (fun s => (orbit S p w s).1) 0 x :=
    fun x hx => by simpa [right] using (h.2.2 x hx).hasFDerivAt.fst.hasDerivAt
  have b : ∀ x ∈ Icc (-S) S, HasDerivAt (fun s => (orbit S p w s).2.1 - s) 0 x := by
    intro x hx
    have d : HasDerivAt (fun s => (orbit S p w s).2.1) 1 x :=
      by simpa [right] using (h.2.2 x hx).hasFDerivAt.snd.fst.hasDerivAt
    simpa only [sub_self] using! d.sub (hasDerivAt_id' x)
  have e := constant hs b ht
  have f := constant hs a ht
  rw [h.1] at e f
  exact ⟨f,sub_eq_zero.mp (by simpa [init] using e)⟩

lemma y_deriv (hb : Base k Z) (hs : 0 < S) {p : Param k l} {w : ℝ}
    (h : Good S p w) {t : ℝ} (ht : t ∈ Ioo (-S) S) :
    HasDerivAt (Y S Z p w) (D k (Y S Z p w t) + p.1^2 * U S p w t ^ 2) t := by
  have he : Y S Z p w =ᶠ[𝓝 t] fun x => (orbit S p w x).2.2.1 := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
    exact eq_y hb hs p w hx
  have d := h.2.2 t (Ioo_subset_Icc_self ht)
  have d' : HasDerivAt (fun x => (orbit S p w x).2.2.1)
      (right w (orbit S p w t)).2.2.1 t :=
    by simpa using d.hasFDerivAt.snd.snd.fst.hasDerivAt
  apply HasDerivAt.congr_of_eventuallyEq _ he
  rw [he.eq_of_nhds]
  simpa only [right,(parameters hs h ht).1,init,U] using d'

theorem family (hk : 2 ≤ k) (hb : Base k Z) (ht : 0 < T) (lt : T < S) (l : ℕ) :
    Graph.Data (sphere (dim k l)) k T Z (Y S Z) (U S) (base S T Z k l) (Good S) := by
  have hs := ht.trans lt
  have short : ∀ t ∈ Icc 0 T, t ∈ Ioo (-S) S :=
    fun t h => ⟨(neg_lt_zero.mpr hs).trans_le h.1,h.2.trans_lt lt⟩
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hb.deriv t).continuousAt
  refine ⟨?_,ht,hb.positive,cz,by omega,hb.start,hb.bounds,hb.analytic,
    fun t _ => hb.deriv t,?_,?_,?_,?_,?_,?_⟩
  · have eq : sphere (dim k l) = Metric.sphere (0 : Dir (dim k l)) 1 := by
      ext c
      simp [sphere]
    rw [eq]
    exact isCompact_sphere _ _
  · intros; funext; simp [Y]
  · intro a c _
    simp [base,Y,orbit,init]
  · intro c _ w
    filter_upwards [local_exists hb hs c w] with p hp
    refine ⟨hp,?_,?_,hp.2.1.snd.snd.snd, fun t h => y_deriv hb hs hp (short t h)⟩
    · rw [eq_y hb hs p w (t := 0) ⟨by linarith,hs.le⟩,hp.1]; rfl
    · by_cases h : p.1 = 0
      · unfold Y; simp only [ite_eq_left h]; exact cz
      · unfold Y; simp only [ite_eq_right h]; exact hp.2.1.snd.snd.fst
  · intro c _ w t h
    apply (joint hb hs c w (short t h)).snd.snd.fst.congr
    have near : ∀ᶠ z : Param k l × ℝ in 𝓝 ((0,c),t), z.2 ∈ Icc (-S) S :=
      continuousAt_snd.eventually (Icc_mem_nhds (short t h).1 (short t h).2)
    filter_upwards [near] with z hz
    exact (eq_y hb hs z.1 w hz).symm
  · intro c _ w t h
    exact (joint hb hs c w (short t h)).snd.snd.snd
  · intro c hc
    let a := decode k l c
    have ag := graph_analytic a false hb.analytic
    have ab := graph_analytic a true hb.analytic
    refine ⟨onGraph a false Z,onGraph a true Z,
      continuous_iff_continuousAt.mpr (fun x => (ag x (mem_univ _)).continuousAt),
      continuous_iff_continuousAt.mpr (fun x => (ab x (mem_univ _)).continuousAt),
      ag,ab,full_expansion hk (decode_ne k l hc) hb.positive,?_⟩
    intro w
    obtain ⟨V,v0,dv,hp⟩ := reference hb c w
    have eq : ∀ t ∈ Icc (-S) S, U S ((0,c) : Param k l) w t = V t := by
      intro t ht'
      exact congrArg (fun z : State k l => z.2.2.2)
        (Tube.unique hs (smooth k l w) (Tube.flow_spec ⟨_,hp S⟩) (hp S) ht')
    refine ⟨(eq 0 ⟨by linarith,hs.le⟩).trans v0,?_⟩
    intro t h
    have st := short t h
    rw [eq t (Ioo_subset_Icc_self st)]
    apply (dv t).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds st.1 st.2] with x hx
    exact eq x hx

end Witness

end
noncomputable section
namespace Witness
open Graph Restriction Endpoint Filter Set Topology

theorem data (k l : ℕ) (hk : 2 ≤ k) {T S : ℝ} (ht : 0 < T) (lt : T < S) :
    ∃ Z : ℝ → ℝ, Base k Z ∧
      Graph.Data (sphere (dim k l)) k T Z (Y S Z) (U S) (base S T Z k l) (Good S) := by
  obtain ⟨Z,h0,hd,hp,hb,ha⟩ := ScalarClock.build (k := k) (by omega)
  have h : Base k Z := ⟨h0,hd,hp,hb,ha⟩
  exact ⟨Z,h,family hk h ht lt l⟩

theorem full_gap (k l : ℕ) (hk : 2 ≤ k) {T S : ℝ} (ht : 0 < T) (lt : T < S) :
    ∃ (Z : ℝ → ℝ) (C : ℝ), 0 < C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∀ c ∈ sphere (dim k l), ∃ w, Good S ((a,c) : Param k l) 0 ∧ Good S ((a,c) : Param k l) w ∧
      base S T Z k l a + C * a^2 < Y S Z ((a,c) : Param k l) w T := by
  obtain ⟨Z,_,H⟩ := data k l hk ht lt
  exact ⟨Z,Graph.graph_gap H⟩

end Witness

end
noncomputable section
namespace Physical
open Graph Restriction Endpoint Filter Set Topology Witness
abbrev Point (l : ℕ) := ℝ × ℝ × (Fin l → ℝ)
variable {k l : ℕ} {S T : ℝ} {Z : ℝ → ℝ}

def evalPart (k l : ℕ) (s : Bool) (R : ℝ) (c : Dir (dim k l)) (u : Point l) :=
  part (decode k l c) s u.1 (u.2.1 / R) (fun i => u.2.2 i + 1)

def perturb (k l : ℕ) (a R : ℝ) : Dir (dim k l) →ₗ[ℝ] (Point l → ℝ) where
  toFun c u := a * evalPart k l false R c u +
    (u.1 - (u.2.1/R)^k) * evalPart k l true R c u
  map_add' c b := by
    funext u
    have e : ∀ s, evalPart k l s R (c+b) u = evalPart k l s R c u + evalPart k l s R b u := by
      intro s
      unfold evalPart part
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : side m = s <;> simp [h,decode,add_mul]
    simp only [e,Pi.add_apply]
    ring
  map_smul' t c := by
    funext u
    have e : ∀ s, evalPart k l s R (t • c) u = t * evalPart k l s R c u := by
      intro s
      unfold evalPart part
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : side m = s <;> simp [h,decode,mul_assoc]
    simp only [e,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def field (p : Param k l) (w R : ℝ) (u : Point l) : Point l :=
  ((q k (u.2.1/R)+p.1) * (1-u.1^2) + w * perturb k l p.1 R p.2 u,
    R*(1+u.1^2-2*u.1*(u.2.1/R)^k),
    fun i => -lambda (k+2) i * (u.2.2 i + 1))

def path (S : ℝ) (Z : ℝ → ℝ) (p : Param k l) (w R t : ℝ) : Point l :=
  ((Y S Z p w t)^k+p.1*U S p w t, R*Y S Z p w t, fun i => extra k l t i - 1)

def Solves (T : ℝ) (F : Point l → Point l) (f : ℝ → Point l) :=
  f 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt f (F (f t)) t

lemma du (hb : Base k Z) (hs : 0 < S) {p : Param k l} {w : ℝ} (h : Good S p w)
    {t : ℝ} (ht : t ∈ Ioo (-S) S) :
    let y := Y S Z p w t
    let x := y^k+p.1*U S p w t
    let u := U S p w t
    let g := fun s => part (decode k l p.2) s x y (extra k l t)
    HasDerivAt (U S p w) (1-x^2 - 2*q k y*x*u + w*(g false + u*g true)) t := by
  dsimp only
  have d := h.2.2 t (Ioo_subset_Icc_self ht)
  have e : HasDerivAt (U S p w) (right w (orbit S p w t)).2.2.2 t :=
    by simpa [U] using! d.hasFDerivAt.snd.snd.snd.hasDerivAt
  rw [eq_y hb hs p w (Ioo_subset_Icc_self ht)]
  obtain ⟨cp,ct⟩ := parameters hs h ht
  simp only [right,cp,ct,init] at e
  by_cases hw : w = 0 <;> simpa [hw,U] using e

theorem solves (hk : 2 ≤ k) (hb : Base k Z) (ht : 0 < T) (lt : T < S)
    {p : Param k l} {w R : ℝ} (h : Good S p w) (hr : 0 < R) :
    Solves T (field p w R) (path S Z p w R) := by
  have hs := ht.trans lt
  constructor
  · have hy : Y S Z p w 0 = 0 := by
      rw [eq_y hb hs p w (t := 0) ⟨by linarith,hs.le⟩,h.1]; rfl
    have hu : U S p w 0 = 0 := by unfold U; rw [h.1]; rfl
    ext i <;> simp [path,hy,hu,extra,zero_pow (show k ≠ 0 by omega)]
  intro t ht'
  have st : t ∈ Ioo (-S) S := ⟨(neg_lt_zero.mpr hs).trans_le ht'.1,ht'.2.trans_lt lt⟩
  have dy := y_deriv hb hs h st
  have dx := Graph.lift dy (du hb hs h st)
  have dz : HasDerivAt (fun s i => extra k l s i - 1)
      (fun i => -lambda (k+2) i * extra k l t i) t := by
    apply hasDerivAt_pi.mpr
    intro i
    convert (((hasDerivAt_id' t).const_mul (lambda (k+2) i)).neg.exp).sub_const 1 using 1 <;> try rfl
    simp only [extra,Pi.neg_apply]
    ring
  have e : R*Y S Z p w t/R = Y S Z p w t := mul_div_cancel_left₀ _ hr.ne'
  have ez : (fun i => extra k l t i - 1 + 1) = extra k l t := by funext i; simp
  simpa only [field,path,perturb,LinearMap.coe_mk,AddHom.coe_mk,evalPart,e,ez,
    sub_add_cancel,speed] using! dx.prodMk ((dy.const_mul R).prodMk dz)
end Physical

end
noncomputable section
namespace Physical
open Graph Restriction Endpoint Filter Set Topology Witness FlowCost
variable {k l : ℕ} {S T H : ℝ} {Z : ℝ → ℝ}

structure Input (k l : ℕ) (H : ℝ) where
  p : Param k l
  w : ℝ
  R : ℝ
  positive : 0 < R
  f : ℝ → Point l
  sol : Solves H (field p w R) f

def observe {Q : Type} (L : Q → (Point l → ℝ) →ₗ[ℝ] ℝ) (i : Input k l H) (q : Q) : Point l :=
  (L q (fun u => (field i.p i.w i.R u).1),L q (fun u => (field i.p i.w i.R u).2.1),
    fun j => L q (fun u => (field i.p i.w i.R u).2.2 j))

def answer (T : ℝ) (i : Input k l H) := (i.f T).2.1

theorem lower (k l : ℕ) (hk : 2 ≤ k) (ht : 0 < T) (th : T ≤ H)
    {Q : Type} (L : Q → (Point l → ℝ) →ₗ[ℝ] ℝ) {ε : ℝ} (he : 0 ≤ ε) {n : ℕ}
    (alg : Can (observe L) (fun (i : Input k l H) z => |answer T i - z| ≤ ε) n
      (fun _ => True)) : dim k l ≤ n := by
  let S := H+1
  have hs : H < S := by unfold S; linarith
  obtain ⟨Z,hb,hdata⟩ := data k l hk ht (th.trans_lt hs)
  obtain ⟨d,hfam⟩ := Graph.reduce hdata
  obtain ⟨a,R,ha,hr,sep⟩ := amplify hfam he
  by_cases hm : dim k l = 0
  · simp [hm]
  let _ : Nonempty (Fin (dim k l)) := ⟨⟨0,Nat.pos_of_ne_zero hm⟩⟩
  have vone : (1 : Dir (dim k l)) ∈ sphere (dim k l) := by
    change ‖(1 : Dir (dim k l))‖ = 1
    exact norm_one
  obtain ⟨_,hg,_,_⟩ := sep 1 vone
  let make := fun (c : Dir (dim k l)) (w : ℝ) (h : Good S ((a,c) : Param k l) w) =>
    (⟨(a,c),w,R,hr,path S Z ((a,c) : Param k l) w R,
       solves hk hb (ht.trans_le th) hs h hr⟩ : Input k l H)
  let i := make 1 0 hg
  have hi : answer T i = R * base S T Z k l a :=
    congrArg (R * ·) (hdata.base_eq a 1 vone)
  let ev := fun q => (L q).comp (perturb k l a R)
  refine FlowCost.adaptive_lower (observe L) _ _ _ _ _ _ _ (dim k l) n (frame ev) ⟨i,?_⟩ alg
  rintro h ⟨j,hj⟩
  have hnz : h ≠ 0 := by
    intro eq
    simp [eq,coord] at hj
  let c := ‖h‖⁻¹ • h
  have hc : c ∈ sphere (dim k l) := by
    change ‖‖h‖⁻¹ • h‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)]
  obtain ⟨w,_,hw,gap⟩ := sep c hc
  let j' := make c w hw
  have hj' : answer T j' = R*Y S Z ((a,c) : Param k l) w T := rfl
  refine ⟨j',?_,?_⟩
  · intro v hv
    change ev v h = 0 at hv
    have hz : L v (perturb k l a R c) = 0 := by
      change ev v c = 0
      simp [c,hv]
    refine Prod.ext ?_ ?_
    swap
    · rfl
    let B : Point l → ℝ := fun u => (Graph.q k (u.2.1/R)+a)*(1-u.1^2)
    change L v (B + (0:ℝ) • perturb k l a R 1) = L v (B + w • perturb k l a R c)
    simp [hz]
  · intro z zi zj
    have le := (abs_le.mp zi).1
    have up := (abs_le.mp zj).2
    linarith only [le,up,hi,hj',gap]

end Physical

namespace Physical
open Restriction FlowCost
/-- Each observation consists of the vector of all components evaluated at one site. -/
theorem point_lower (k l : ℕ) (hk : 2 ≤ k) {T H : ℝ} (ht : 0 < T) (th : T ≤ H)
    {ε : ℝ} (he : 0 ≤ ε) {n : ℕ}
    (alg : Can (fun (i : Input k l H) v => field i.p i.w i.R v)
      (fun i z => |answer T i - z| ≤ ε) n (fun _ => True)) :
    Nat.choose ((l+2)+(k+1)) (k+1) ≤ n := by
  let L : Point l → (Point l → ℝ) →ₗ[ℝ] ℝ := fun v =>
    { toFun := fun f => f v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact lower k l hk ht th L he alg

end Physical

end
noncomputable section
namespace Physical
open Restriction Graph Endpoint Witness
variable {k l : ℕ}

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

lemma unitPow {f : Point l → ℝ} (h : Poly l 1 f) (j : ℕ) :
    Poly l j (fun s => f s ^ j) := by simpa only [one_mul] using Poly.power j h

lemma coord (l : ℕ) (R : ℝ) : Poly l 1 (fun s => s.2.1 / R) := by
  simpa only [div_eq_mul_inv,mul_comm] using Poly.scale R⁻¹ (Poly.y (l:=l))

lemma deg_part (s : Bool) (R : ℝ) (c : Dir (dim k l)) :
    Poly l (if s then 1 else k+1) (evalPart k l s R c) := by
  unfold evalPart part
  apply Poly.sum
  intro m
  by_cases h : side m = s
  · simp only [ite_eq_left h]
    apply Poly.scale
    have hz : Poly l (∑ i, (digit m i).val) (fun u => ∏ i, (u.2.2 i+1)^(digit m i).val) :=
      Poly.prod (d := fun i => (digit m i).val)
        (fun i => unitPow ((Poly.z i).plus (Poly.const _ 1)) _)
    apply Poly.mono (((unitPow Poly.x (xp m)).times (unitPow (coord l R) (remY m))).times hz)
    cases s
    · have h' : ¬ hidden m := by simpa [side] using h
      simp only [Bool.false_eq_true,ite_false,remY,ite_eq_right h']
      have := total m
      omega
    · exact affine_rem (by simpa [side] using h)
  · simp only [ite_eq_right h]; exact Poly.const _ _

def PolynomialField (d : ℕ) (F : Point l → Point l) :=
  Poly l d (fun s => (F s).1) ∧ Poly l d (fun s => (F s).2.1) ∧
  ∀ i, Poly l d (fun s => (F s).2.2 i)

theorem degree (hk : 2 ≤ k) (p : Param k l) (w R : ℝ) :
    PolynomialField (k+1) (field p w R) := by
  have hx := Poly.x (l:=l)
  have hy := coord l R
  have yk := unitPow hy k
  have xx := unitPow hx 2
  have a := (Poly.scale (k:ℝ) (unitPow hy (k-1))).plus (Poly.const _ p.1)
  have b := (Poly.const _ 1).minus xx
  have g : Poly l (k+1) (evalPart k l false R p.2) := deg_part false R p.2
  have f : Poly l 1 (evalPart k l true R p.2) := deg_part true R p.2
  refine ⟨?_,?_,?_⟩
  · exact ((a.times b).mono (by omega)).plus
      (Poly.scale w ((Poly.scale p.1 g).plus (((hx.mono (by omega)).minus yk).times f)))
  · exact Poly.scale R (((Poly.const _ 1).plus (xx.mono (by omega))).minus
      (((Poly.scale 2 hx).times yk).mono (by omega)))
  · intro j
    exact Poly.scale _ (((Poly.z j).plus (Poly.const _ 1)).mono (by omega))

end Physical

end
noncomputable section
namespace Physical
open Restriction FlowCost

/-- All polynomial vector fields of the indicated total degree on l+2
    coordinates with a solution from zero through H. Only the field
    is exposed to a query. -/
structure Problem (l d : ℕ) (H : ℝ) where
  F : Point l → Point l
  deg : PolynomialField d F
  f : ℝ → Point l
  sol : Solves H F f

variable {l d : ℕ} {H T : ℝ}

def measure {Q : Type} (L : Q → (Point l → ℝ) →ₗ[ℝ] ℝ)
    (i : Problem l d H) (q : Q) : Point l :=
  (L q (fun u => (i.F u).1),L q (fun u => (i.F u).2.1),
    fun j => L q (fun u => (i.F u).2.2 j))

lemma restrict_can {I J Q B : Type} (emb : I → J)
    (readout : J → Q → B) (ok : J → ℝ → Prop)
    (n : ℕ) (A : J → Prop) (h : Can readout ok n A) :
    Can (fun i => readout (emb i)) (fun i => ok (emb i)) n (fun i => A (emb i)) := by
  induction n generalizing A with
  | zero =>
    obtain ⟨z,hz⟩ := h
    exact ⟨z,fun i => hz (emb i)⟩
  | succ n ih =>
    rw [Can] at h ⊢
    rcases h with ⟨z,hz⟩ | ⟨q,hq⟩
    · exact Or.inl ⟨z,fun i => hz (emb i)⟩
    · exact Or.inr ⟨q,fun y => ih _ (hq y)⟩

/-- One observed coordinate, one positive time, deterministic adaptive
    probes, finite absolute error. The existence horizon may be later. -/
theorem class_lower (l d : ℕ) (hd : 3 ≤ d) (ht : 0 < T) (th : T ≤ H)
    {Q : Type} (L : Q → (Point l → ℝ) →ₗ[ℝ] ℝ) {ε : ℝ} (he : 0 ≤ ε) {n : ℕ}
    (alg : Can (measure L) (fun (i : Problem l d H) z => |(i.f T).2.1 - z| ≤ ε) n
      (fun _ => True)) : Nat.choose ((l+2)+d) d ≤ n := by
  cases d with
  | zero => omega
  | succ k =>
    have hk : 2 ≤ k := by omega
    let emb : Input k l H → Problem l (k+1) H := fun i =>
      ⟨field i.p i.w i.R,degree hk i.p i.w i.R,i.f,i.sol⟩
    exact lower k l hk ht th L he (restrict_can emb _ _ _ _ alg)

theorem class_point_lower (l d : ℕ) (hd : 3 ≤ d) (ht : 0 < T) (th : T ≤ H)
    {ε : ℝ} (he : 0 ≤ ε) {n : ℕ}
    (alg : Can (fun (i : Problem l d H) => i.F) (fun i z => |(i.f T).2.1 - z| ≤ ε)
      n (fun _ => True)) : Nat.choose ((l+2)+d) d ≤ n := by
  let L : Point l → (Point l → ℝ) →ₗ[ℝ] ℝ := fun v =>
    { toFun := fun f => f v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact class_lower l d hd ht th L he alg

end Physical

end
end

/-! ## Ambient -/
section
/-! # The adaptive lower bound with an unknown invariant subspace -/
noncomputable section
namespace Physical
open FlowCost
variable {l m d : ℕ} {T H : ℝ}

/-- The promised subspace is the range of some linear map from l+2
    coordinates. The map need not be injective. It is not a query reply. -/
def Invariant (l : ℕ) (F : Point m → Point m) : Prop :=
  ∃ E : Point l →ₗ[ℝ] Point m, ∀ x, ∃ y, F (E x) = E y

def drop (le : l ≤ m) (x : Point m) : Point l :=
  (x.1,x.2.1,fun i => x.2.2 (Fin.castLE le i))

def pad (l m : ℕ) : Point l →ₗ[ℝ] Point m where
  toFun x := (x.1,x.2.1,fun i => if h : i.val < l then x.2.2 ⟨i.val,h⟩ else 0)
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    by_cases h : i.val < l <;> simp [h]
  map_smul' t x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    by_cases h : i.val < l <;> simp [h]

lemma undo (le : l ≤ m) (x : Point l) : drop le (pad l m x) = x := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  simp [drop,pad]

lemma poly_prod {ι : Type} {a : ι → ℕ} {f : ι → Point m → ℝ}
    (h : ∀ i, Poly m (a i) (f i)) (s : Finset ι) :
    Poly m (∑ i ∈ s, a i) (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Poly.const _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i).times ih

lemma pull (le : l ≤ m) {f : Point l → ℝ} (h : Poly l d f) :
    Poly m d (fun u => f (drop le u)) := by
  induction h with
  | const => exact Poly.const _ _
  | x => exact Poly.x
  | y => exact Poly.y
  | z i => exact Poly.z (Fin.castLE le i)
  | mono _ h ih => exact ih.mono h
  | plus _ _ ih ig => exact ih.plus ig
  | minus _ _ ih ig => exact ih.minus ig
  | scale b _ ih => exact Poly.scale b ih
  | times _ _ ih ig => exact ih.times ig
  | power j _ ih => exact Poly.power j ih
  | sum _ ih => exact Poly.sum ih
  | prod _ ih => exact poly_prod ih Finset.univ

def extended (le : l ≤ m) (p : Problem l d H) : Problem m d H where
  F x := pad l m (p.F (drop le x))
  deg := by
    refine ⟨pull le p.deg.1,pull le p.deg.2.1,?_⟩
    intro i
    by_cases h : i.val < l
    · simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left h]
      exact pull le (p.deg.2.2 ⟨i.val,h⟩)
    · simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right h]
      exact Poly.const _ _
  f t := pad l m (p.f t)
  sol := by
    refine ⟨by simp [p.sol.1],?_⟩
    intro t ht
    dsimp only
    rw [undo]
    let E := (pad l m).toContinuousLinearMap
    exact E.hasFDerivAt.comp_hasDerivAt t (p.sol.2 t ht)

theorem promised (le : l ≤ m) (p : Problem l d H) :
    Invariant l (extended le p).F :=
  ⟨pad l m,fun x => ⟨p.F (drop le (pad l m x)),rfl⟩⟩

end Physical

namespace Physical
open FlowCost
variable {l m d : ℕ} {T H : ℝ} {Q : Type}

def ignoreExtra (le : l ≤ m) : (Point l → ℝ) →ₗ[ℝ] (Point m → ℝ) where
  toFun f x := f (drop le x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reply (le : l ≤ m) (p : Problem l d H)
    (L : Q → (Point m → ℝ) →ₗ[ℝ] ℝ) (q : Q) :
    measure L (extended le p) q =
      pad l m (measure (fun v => (L v).comp (ignoreExtra le)) p q) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  by_cases h : i.val < l
  · simp only [measure,extended,pad,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left h]
    rfl
  · simp only [measure,extended,pad,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right h]
    exact map_zero (L q)

lemma simulate {I J B C : Type} (emb : I → J) (e : B → C)
    (small : I → Q → B) (big : J → Q → C) (ok : J → ℝ → Prop)
    (same : ∀ i q, big (emb i) q = e (small i q))
    (n : ℕ) {A : J → Prop} {D : I → Prop} (inc : ∀ i, D i → A (emb i))
    (h : Can big ok n A) :
    Can small (fun i => ok (emb i)) n D := by
  induction n generalizing A D with
  | zero =>
    obtain ⟨z,hz⟩ := h
    exact ⟨z,fun i hi => hz (emb i) (inc i hi)⟩
  | succ n ih =>
    rw [Can] at h ⊢
    rcases h with ⟨z,hz⟩ | ⟨q,hq⟩
    · exact Or.inl ⟨z,fun i hi => hz (emb i) (inc i hi)⟩
    · refine Or.inr ⟨q,fun y => ih ?_ (hq (e y))⟩
      intro i hi
      exact ⟨inc i hi.1,(same i q).trans (congrArg e hi.2)⟩

/-- The basis of the invariant subspace is not given to the algorithm.
    The ambient space has m+2 coordinates, and the promise is at most l+2.
    The time of observation T may be strictly less than the horizon H. -/
theorem invariant_lower (le : l ≤ m) (hd : 3 ≤ d) (ht : 0 < T) (th : T ≤ H)
    (L : Q → (Point m → ℝ) →ₗ[ℝ] ℝ) {ε : ℝ} (he : 0 ≤ ε) {n : ℕ}
    (alg : Can (measure L) (fun (i : Problem m d H) z => |(i.f T).2.1 - z| ≤ ε) n
      (fun i => Invariant l i.F)) : Nat.choose ((l+2)+d) d ≤ n := by
  let L' := fun v => (L v).comp (ignoreExtra le)
  apply class_lower l d hd ht th L' he
  exact simulate (extended (d:=d) (H:=H) le) (pad l m) (measure L') (measure L)
    (fun (i : Problem m d H) z => |(i.f T).2.1 - z| ≤ ε)
    (fun i q => reply le i L q) n (fun i _ => promised le i) alg

theorem invariant_point_lower (le : l ≤ m) (hd : 3 ≤ d) (ht : 0 < T) (th : T ≤ H)
    {ε : ℝ} (he : 0 ≤ ε) {n : ℕ}
    (alg : Can (fun (i : Problem m d H) => i.F) (fun i z => |(i.f T).2.1 - z| ≤ ε) n
      (fun i => Invariant l i.F)) : Nat.choose ((l+2)+d) d ≤ n := by
  let L : Point m → (Point m → ℝ) →ₗ[ℝ] ℝ := fun v =>
    { toFun := fun f => f v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact invariant_lower le hd ht th L he alg

end Physical
end
end

/-! ## Probe -/
section
noncomputable section
namespace Physical
open FlowCost
variable {l m d : ℕ} {T H : ℝ} {Q : Type}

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
  choose L' h using fun q => (L q).exists_extend
  have same : test L = (measure L' : Problem m d H → Q → Point m) := by
    funext i q
    unfold test
    rw [← h q]
    rfl
  rw [same] at alg
  exact invariant_lower le hd ht th L' he alg

end Physical
end
end
