# What separates a single observed endpoint?

The difficulty is that changing the field along a polynomial direction can leave the measured coordinate unchanged to first order. The graph construction converts a displacement transverse to an almost invariant curve into a **weighted square** in the measured coordinate's equation. A clock change makes that square accumulate with a positive weight. The formal proof needs just one admissible endpoint change per direction, at a scale fixed before the queries.

## 1. Quantifiers

Write k for the graph degree, so the intended polynomial field degree is k+1. In this note Z denotes the limiting scalar path. Let D(y) = 1 − y²ᵏ and fix T > 0. Write Y for the measured path at finite scale and U for the transverse displacement divided by a. The conclusion of `Graph.graph_gap` is

$$
\exists C>0\quad \forall\text{ sufficiently small }a>0\quad
\forall c\in K\quad \exists w\in\mathbb R:
\quad Y_{a,c,w}(T)>Y_{a,c,0}(T)+Ca^2.
$$

Here K is compact. Both witnesses must satisfy the supplied admissibility predicate. The base endpoint is independent of c. The stronger requirement of a single common base **input** enters through the realization hypothesis in `Graph.query_lower`.

## 2. A shorter decay proof

The limiting scalar equation is Z′ = 1 − Zⁿ, n = 2k. On [0,1] the elementary bounds

$$
n Z^n (1-Z)\le 1-Z^n\le n(1-Z)
$$

show by differentiation that exp(nt)(1−Z) increases weakly, while exp(n(t−Z))(1−Z) decreases weakly. Both start at one. Thus the first expression lies between 1 and exp(n) and has a positive limit. This proves the decay estimate used by the trace argument without expanding an inverse integral.

## 3. From an expansion to a nonzero trace

The required signal is f(t) = g(t)/D(Z(t)) + t b(t). The hypothesis `Trace.Expansion` asks for a multiplier and an expansion of the multiplied trace as a finite sum of terms

$$
(A_i+tB_i)(1-Z(t))^{j_i}\exp(-\nu_i t).
$$

The pairs (νᵢ,jᵢ) are distinct, 0 ≤ νᵢ < 1 and at least one pair of coefficients (Aᵢ,Bᵢ) is nonzero. The intended multiplier is D(Z). If f vanished near zero, real analyticity on the line would force it to vanish everywhere. Remove zero terms, select the slowest rate νᵢ + n jᵢ and multiply out that exponential. Each faster term tends to zero, even with its linear factor. The surviving affine function would then tend to zero after multiplication by a factor with a nonzero limit. Both its coefficients must vanish, contradicting the choice of term.

This proves independence once the expansion is supplied. The explicit construction in Section 7 supplies this expansion for every nonzero direction.

## 4. Why energy separates directions

At zero scale write V = U/D(Z). The proof checks the quotient derivative and obtains

$$
V_w' = 1+w\{f+b(V_w-t)\},\qquad V_w(0)=0.
$$

Analyticity at zero and the nonzero germ give a sign s with sf > 0 on a short right interval. Choose a sign p so that pb ≥ 0 there, including the case b vanishes near zero. Put w = pr with r > 0 and H = sp(V_w−t). Then H′ = r(sf) + wbH. Multiplication by the positive integrating factor exp(−w∫b) gives H ≥ 0, and a second derivative comparison gives H(t) ≥ r∫₀ᵗ sf. On the second half of a fixed short interval this lower bound grows linearly in r. Hence the weighted integral of V² with strictly positive continuous weight is unbounded.

This proof makes no analyticity assumption on the dependence of the energy on w. For each c choose a finite w giving a limiting energy gain greater than one. The local solution and continuity assumptions must hold near scale zero for each such fixed strength. They are stronger in this respect than assumptions restricted to one preassigned small interval of strengths.

## 5. Transfer and endpoint separation

The positive minimum of D along the limiting path allows a common lower bound d > 0 on nearby admissible paths. For a fixed witness strength, continuity in time and parameters on the compact time interval transfers the strict energy margin to a neighborhood of (0,c). Compactness of K then makes the range of small scales common to all directions. The choice of w may vary across that cover.

The proof uses the clipped clock

$$
C_d(y)=\int_0^y\frac{d}{\max(d,D(s))}\,ds .
$$

It is increasing and 1-Lipschitz. Along the paths the clipping is inactive. From Y′ = D(Y) + a²U² and V = U/D(Y), one obtains

$$
C_d(Y(T)) = d\left(T+a^2\int_0^T D(Y(t))V(t)^2\,dt\right).
$$

An energy gain strictly greater than one therefore increases the actual observed endpoint by more than d a². This gives a sufficient lower bound. No optimal asymptotic constant or optimal strength is claimed.

## 6. Turning a gap into a query lower bound

A positive dilation R can be chosen so that R d a² > 2ε. For any strategy, run the base input first. Each query supplies one scalar linear constraint on perturbation coefficients. Elimination leaves a nonzero direction if the transcript has fewer than m queries. Normalization preserves all zero replies of those linear tests. The realization assumption then gives an alternate input with the very same transcript. No output is within ε of both targets. This proves the lower bound even for strategies that stop early.

## 7. Counting and detecting all directions

Write r = l+2 and d = k+1 with k ≥ 2. A multiset of k+1 symbols from x, y, l extra variables and a slack symbol encodes one monomial of degree at most d. The multiplicity of the slack symbol is the unused degree. There are exactly choose(r+d,d) such multisets.

Divide these multisets into two parts.

- With fewer than k copies of y, use the monomial directly in g.
- With at least k copies of y, remove k of them. At most one non-slack factor remains. Use this residual monomial in b, multiplying b by x − yᵏ in the field.

On the graph x = yᵏ, a residual monomial with x exponent i and y exponent j acquires exponent ki+j. Since 0 ≤ j < k, this exponent recovers i and j. The extra coordinates contribute an exponential rate in [0,1). The rate is a base-(k+2) fraction whose digits are the remaining exponents. Permuting these extra coordinates and their rates together leaves the trace unchanged. The graph exponent, rate and choice of part recover the full original multiset, including slack.

The finite polynomials for each part are expanded at y = 1. The factor D on the second part is a nonzero polynomial. Because at least one original coefficient is nonzero, at least one pair in the final expansion survives. This justifies using the trace lemma for every direction. In particular no isomorphism onto the full polynomial space needs to be assumed for this lower-bound construction.

For r = 2 and d = 3 there are seven visible monomials, namely 1, x, x², x³, y, xy, x²y. The other three give the residuals 1, x and y. Along the curve alone the latter would be invisible in the original field. After rescaling, they contribute to the feedback term of the limiting transverse equation.

## 8. Local existence and the analytic clock

For a continuously differentiable autonomous field and one known reference solution on a finite symmetric interval, cut off the field outside a larger ball. The modified field has a uniform bound and a global Lipschitz bound. Picard–Lindelöf and a Grönwall estimate keep nearby solutions in the region on which the fields agree. Apply the same estimate in reverse time. This gives existence, local uniqueness and continuity in initial condition and time along the reference solution.

For the scalar clock use the power series

$$
 A_n(x) = \sum_{j=0}^\infty \frac{x^{nj+1}}{nj+1},\qquad |x|<1 .
$$

Its derivative is 1/(1−xⁿ). The local analytic inverse yields analyticity of a scalar trajectory satisfying the clock equation and staying in that interval.

## 9. Constructing the family and returning to physical variables

In the files Z is the limiting y coordinate. The extra coordinates in the equations below are translated to start at zero. Let p = (a,c), and first consider a fixed w. Include constant copies of a and c and a clock t′ = 1 in the autonomous system. For w = 0 the construction sets the stored coefficient vector to zero, so the common base is independent of c even at the level of the initial state of this auxiliary system. At a = 0 the scalar path is Z and the U equation is linear. The integrating factor gives a solution through every finite horizon. The local existence argument of Section 8 applies to this reference solution.

For the scalar equation the field can be truncated outside the unit interval. The truncated equation has a global solution. A first hit of either endpoint would contradict uniqueness against the constant solution at that endpoint. This proves that Z remains strictly inside the interval and the truncation never acts. For positive time the derivative is positive. Section 8 then gives global real analyticity.

The construction uses a symmetric auxiliary time interval [−S,S] strictly larger than the requested interval. The theorem on physical coordinates uses a promised time horizon H and observation time T with 0 < T ≤ H. The proof takes S = H+1. The physical coordinates are

$$
 x=Y^k+aU,\qquad v=RY,\qquad z_i=\exp(-\lambda_i t)-1 .
$$

Write y = v/R, and evaluate g and b at (x,y,z+1). For R > 0 the equations are

$$
 \dot x=(k y^{k-1}+a)(1-x^2)+w\big(a g+(x-y^k)b\big),\quad
 \dot v=R(1+x^2-2xy^k),\quad
 \dot z_i=-\lambda_i (z_i+1).
$$

The observation is v(T). The dilation affects only the second coordinate. The same coefficient map appears in the first component for every query. A linear functional evaluated on that map is one scalar constraint on c. The other components do not depend on w or c. Choosing R before running the algorithm turns the strict measured gap into a difference greater than twice the prescribed tolerance.

## 10. Scope of the input and oracle

The formal input includes a field and a path with a zero initial value and the required derivative at each time in [0,H]. Only field replies are available to the decision tree. A path supplies the mathematical target and cannot be inspected by the strategy. This formulation quantifies over solution pairs. The ordinary uniqueness theorem for polynomial vector fields justifies reading the target as a function of the field. The lower bound uses explicitly constructed solutions and does not need to appeal to general uniqueness.

The degree predicate uses the usual formation rules on coordinates, constants, sums, products and powers, with total degrees added under multiplication. Dilation by a fixed scalar and translation of individual coordinates respect the indicated bounds. No field-dependent choice of query type, basis or input coordinates is available to the algorithm.

The probe map is a real linear functional on scalar functions, shared among the components. No continuity is required. Restricting it to polynomials gives a polynomial-space functional. Conversely an algebraic functional on a subspace extends to the full vector space by extending a basis. The proof of `Physical.invariant_polynomial_lower` applies Mathlib’s linear extension theorem and proves equality of the replies. Point evaluation has its own explicit formal corollary.

An information lower bound does not imply a lower bound on wall-clock time, numerical instability, or a particular internal representation used by an algorithm.

## 11. Passing to the promised class

In the formal notation l+2 is the active cap and m+2 is the ambient dimension, where l ≤ m. The predicate `Invariant l F` means the range of some linear map from l+2 coordinates into the ambient space is invariant under F. The map can have a kernel. Every such range has dimension at most l+2, and every subspace of dimension at most l+2 can be represented in this way by choosing a spanning list and padding it with zeros.

The proof can use the particular embedding that pads the active coordinates with zeros. An input field in the smaller space gives an ambient field by discarding the extra arguments, applying the smaller field and padding its output. The path pads in the same way. A linear query in the larger space acts on the smaller polynomials via composition with the coordinate projection. Its reply is the padded smaller reply. This simulates the entire ambient decision tree on the smaller space, including any early stopping. The adaptive lower bound follows even though all hard examples in this reduction use a single coordinate subspace.
