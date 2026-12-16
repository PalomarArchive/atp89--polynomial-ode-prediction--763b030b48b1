# An adaptive query lower bound for one coordinate of a polynomial flow

**Amos Poznanski** · Lean 4.36.0 and Mathlib · Apache-2.0

How much of a differential equation must an algorithm learn to predict a single number? Even when the target is just one coordinate at one time, some polynomial systems require at least as many vector replies as there are scalar monomials in the active variables. For two active variables and degree three, this rules out every deterministic strategy with a worst-case budget of nine queries.

## The claim

Let $F$ be an unknown autonomous polynomial vector field on $\mathbb R^n$ of total degree at most $d$ per component, with $d\ge 3$. Assume $F(S)\subseteq S$ for some linear subspace of dimension at most $r$, where $2\le r\le n$. Its basis is unknown. A solution $X$ of $X'=F(X)$ with $X(0)=0$ exists through $H$. Fix $0<T\le H$ and an absolute tolerance $\varepsilon\ge 0$. The field coefficients have no common bound.

For a deterministic algorithm to return a real number within $\varepsilon$ of $X_2(T)$ on every such input, its worst-case number of vector replies must satisfy

$$
N\ge \binom{r+d}{d}.
$$

The result covers two models of exact information.

* **Point evaluations** · `Physical.invariant_point_lower` allows a query at any point in the ambient space. The reply is the entire vector field there.
* **Shared linear measurements** · `Physical.invariant_polynomial_lower` allows any real linear functional on the scalar polynomial space. The query applies that same functional to every field component and returns the vector of results.

Both models allow arbitrary deterministic choices based on earlier replies, including early stopping. Only the number of replies is counted. The result gives no matching upper bound, time complexity, numerical stability guarantee, or noisy-data bound. It does not assert that every successful algorithm reconstructs the field internally.

## Why one coordinate is difficult

In a simpler system with $x'=1$ and $y'=p(x)$, a single linear functional integrating the second component along the known path of the first can return the endpoint directly. Counting unknown coefficients alone therefore cannot prove a lower bound.

Our construction starts with a single base field. A change to just one component makes every vector reply impose at most one scalar linear constraint on the perturbation. Fewer queries than coefficient directions leave a nonzero direction invisible to the transcript. The hard step is proving that some perturbation in every missed direction changes the chosen coordinate enough.

A polynomial graph gives a measured velocity containing a squared transverse displacement. Scaling the visible and graph-vanishing perturbations differently retains both in a limiting linear equation. Independence of a finite exponential expansion then implies an energy change. Compactness makes the scale common to all directions, and a dilation fixed before the queries makes the endpoint gap exceed twice the tolerance. See [Proof.md](Proof.md) for details.

## Audit guide

Read [Challenge.lean](Challenge.lean) for the complete definitions and statements. Its only two holes are intentional challenge placeholders. [Solution.lean](Solution.lean) proves both statements independently of the Challenge. The notation in Lean uses `m+2` ambient coordinates, `l+2` as the dimension cap, and `n` as the query budget.

* `FlowCost.Can` defines a decision tree. A leaf must return one acceptable answer for every surviving input.
* `Physical.Poly` describes polynomial functions by formation rules with upper bounds on total degree. `Physical.Problem` pairs a field with a solution witness. Only the field is queried. `Physical.Invariant` represents a subspace by the range of a possibly noninjective linear map.
* `Witness.full_gap` proves endpoint separation for a full sphere of perturbation directions. `Physical.solves` and `Physical.degree` check the constructed solutions and degree bounds.
* `Physical.lower` proves indistinguishability for the witness family. `Physical.class_lower` lifts this to the active space. `Physical.invariant_lower` simulates an ambient decision tree by padding the active space with zeros. Algebraic linear extension handles probes defined only on polynomials.

To replay with the pinned toolchain and Lake, run the following in a fresh checkout.

```sh
lake exe cache get $(awk '$1 == "public" && $2 == "import" {print $3}' Solution.lean Challenge.lean)
lake build
```

Lake builds any additional missing modules. The comparison targets are pinned in [comparator.json](comparator.json). The GitHub Actions workflow calls Palomar's full verification pipeline.

## Provenance and review

Amos Poznanski directed the investigation. OpenAI assistants contributed substantially to the mathematical arguments, experiments, Lean development and exposition. Guided Nested Evo-QFON experiments explored polynomial identities. No numerical experiment is a premise of either theorem. See [formalization.yaml](formalization.yaml) for the structured disclosure.

The common-kernel argument has a precedent in [Wasilkowski, Lemma 3.1 (1984)](https://doi.org/10.1016/0898-1221(84)90063-4). [Kacewicz (2018)](https://doi.org/10.1016/j.jco.2018.02.002) studies the complexity of initial value problems with nonadaptive information. The claim here concerns the finite lower bound in the stated polynomial and shared-probe model. No independent review or priority determination is claimed.
