-- Prove2me | Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform
-- name    : InterferenceDecision_Platform
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:12.047955+00:00
-- url     : https://prove2.me/theorems/3c94d418-dcc4-5d40-8d21-f46707825603
-- title:
--   The inventory-constrained platform, its experiment, GTE, ADE_a, sign-consistency, ν^Z_i, the experiment law, FPP and the moments V(z), C_j(z,z'), σ̃²_a
-- statement:
--   **Platform** (§3.1-3.2, pp. 9-12). $K$ listings, states $k\in\{0,\dots,K\}$ (booked listings), aggregate arrival rate $\lambda$, control/treatment booking probabilities $p_0(k),p_1(k)$, departure rates $\tau(k)$. The standing assumptions (`Platform.Valid`): $K\ge1$, $\lambda>0$, Assumption 3.1 for $p_0$ and $p_1$ ($p_z(0)>\dots>p_z(K)=0$, $p_z(k)\le1$), Assumption 3.2 with $\tau(0)=0$ ($0<\tau(1)\le\dots\le\tau(K)$).
--
--   **Steady states.** The generator (1) with birth rates $b(k)$ and death rates $\tau(k)$; $\pi$ is the unique solution of $\pi Q=0$, $\sum_{k=0}^K\pi(k)=1$. $\pi_z$ uses $b=\lambda p_z$, $\pi_a$ uses $b=\lambda q_a$ with $q_a(k)=(1-a)p_0(k)+ap_1(k)$ (3). $\rho_z=\sum_{k=0}^K\pi_z(k)p_z(k)$, $GTE=\rho_1-\rho_0$ (4), $ADE_a=\sum_k\pi_a(k)(p_1(k)-p_0(k))$ (7).
--
--   **Sign-consistency** (Definition 3.1). Positive: $p_1\ge p_0$; negative: $p_1\le p_0$; sign-consistent: positive or negative; strictly positive/negative: in addition strict at some $k$; strictly sign-consistent: strictly positive or strictly negative.
--
--   **State seen by customers** ((22), (48)-(50)). $M(m,k')=\big(\prod_{\kappa=k'+1}^m\frac{\tau(\kappa)}{\lambda+\tau(\kappa)}\big)\frac{\lambda}{\lambda+\tau(k')}$ for $k'\le m$ and $0$ otherwise ($=\lambda(\lambda I-D)^{-1}$, $D$ the pure death generator). The booking step (48) is $\nu^\dagger(k)=\nu(k)(1-q(k))+\nu(k-1)q(k-1)$, $\nu^\dagger(0)=\nu(0)(1-q(0))$, and $\nu_{i+1}=\nu_i^\dagger M$ with $q=p_{Z_i}$. `lawSeen ν₁ ζ i` is $\nu^Z_{i+1}$ (customers indexed from $0$).
--
--   **Experiment law** (§3.2). The first $N$ customers: $X_1\sim\nu_1$, $Z_i$ i.i.d. Bernoulli($a$), $Y_i\sim$ Bernoulli($p_{Z_i}(X_i)$), $X_{i+1}\sim M(X_i+Y_i,\cdot)$. For a deterministic $Z$ the same law without the assignment weights gives $E[\widehat{GTE}_N\mid Z]$. $FPP_N=P(|\hat T_N|>\Phi_{\alpha/2})$ (16).
--
--   **Moments** (8)-(11). With the chain started in $\pi_a$ just before customer 1: $m_z=\sum_k\pi_a(k)p_z(k)$, $V(z)=\sum_k\pi_a(k)[p_z(k)(1-m_z)^2+(1-p_z(k))m_z^2]$, $C_j(z,z')=E_{\pi_a}[(Y_1-m_z)(Y_j-m_{z'})\mid Z_1=z,Z_j=z']$ ($j\ge2$), and $\tilde\sigma_a^2=V(0)/(1-a)+V(1)/a+2\sum_{j\ge2}[C_j(0,0)+C_j(1,1)-C_j(0,1)-C_j(1,0)]$.
--
--   **Formalization Note.** Customer types are averaged out: $\lambda$ and $p_z$ are the data (every typed model induces them). The printed (2) and normalization of $\pi$ sum from $k=1$, a typo for the state space $\{0,\dots,K\}$. $\pi$ is defined by unique choice; under `Valid` the solution exists and is unique. The continuous-time model enters only through the finite-$N$ law of $(X_i,Z_i,Y_i)$ given by the paper's (48)-(50). $C_j$ is written in closed form by the Markov property: $\sum_{k,y}\pi_a(k)p_z(k)^y(1-p_z(k))^{1-y}(y-m_z)\sum_{k'}(M(k+y,\cdot)T_a^{j-2})(k')(p_{z'}(k')-m_{z'})$, with $T_a(k,k')=\sum_yq_a(k)^y(1-q_a(k))^{1-y}M(k+y,k')$. A booking in state $K$ (probability $0$) leaves the state at $K$. The series in $\tilde\sigma^2_a$ is a `tsum` and Theorem 3.1 asserts its summability. FPP uses $|\hat T_N|$, as in the decision rule (15) and the second expression of (16).
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, §3.1-3.5, §5.1, Appendix B.3, pp. 9-17, 24-26, 62-64

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open Finset

/-!
# The inventory-constrained platform and its Bernoulli customer-randomized experiment

arXiv:2410.06580v4, Sections 3.1-3.5 (pp. 9-17), Section 5.1 (pp. 24-26) and Appendix B.3
((48)-(50), pp. 62-64).
-/

namespace InterferenceDecision

/-- The data of an inventory-constrained platform with a binary treatment (Sections 3.1-3.2,
pp. 9-12): `K` listings (states `k ∈ {0, …, K}` = number of booked listings), the aggregate Poisson
arrival rate `λ = lam`, the control and treatment booking probabilities `p₀(k)`, `p₁(k)` (customer
types averaged out, `p_z(k) = λ⁻¹ ∑_γ λ_γ p_{γ,z}(k)`), and the departure rates `τ(k)`.

The standing assumptions are the separate predicate `Platform.Valid`. -/
structure Platform (K : ℕ) where
  /-- aggregate arrival rate `λ` -/
  lam : ℝ
  /-- control booking probability `p₀(k)` -/
  p0 : Fin (K + 1) → ℝ
  /-- treatment booking probability `p₁(k)` -/
  p1 : Fin (K + 1) → ℝ
  /-- departure rate `τ(k)` in state `k` -/
  tau : Fin (K + 1) → ℝ

/-- Assumption 3.1 (p. 10) for a booking-probability vector, together with its range as a
probability: `p(0) > p(1) > ⋯ > p(K − 1) > p(K) = 0` and `p(k) ≤ 1`. -/
def BookingAssumption {K : ℕ} (p : Fin (K + 1) → ℝ) : Prop :=
  StrictAnti p ∧ p (Fin.last K) = 0 ∧ ∀ k, p k ≤ 1

/-- Assumption 3.2 (p. 10) with `τ(0) = 0` (state `0` has no booked listing to free):
`0 < τ(1) ≤ τ(2) ≤ ⋯ ≤ τ(K)`. -/
def DepartureAssumption {K : ℕ} (tau : Fin (K + 1) → ℝ) : Prop :=
  tau 0 = 0 ∧ (∀ k, k ≠ 0 → 0 < tau k) ∧ Monotone tau

namespace Platform

variable {K : ℕ} (P : Platform K)

/-- The standing assumptions of Sections 3.1-3.2: at least one listing, `λ > 0`, Assumption 3.1 for
`p₀` and `p₁`, Assumption 3.2 for `τ` (with `τ(0) = 0`). -/
def Valid : Prop :=
  1 ≤ K ∧ 0 < P.lam ∧ BookingAssumption P.p0 ∧ BookingAssumption P.p1 ∧ DepartureAssumption P.tau

/-- The booking probability `p_z` of treatment status `z` (`true` = treatment `1`, `false` =
control `0`). -/
def p (z : Bool) : Fin (K + 1) → ℝ := if z then P.p1 else P.p0

/-- (3): `q_a(k) = (1 − a) p₀(k) + a p₁(k)`, the booking probability of an arriving customer in an
experiment with treatment allocation `a`. -/
def qa (a : ℝ) (k : Fin (K + 1)) : ℝ := (1 - a) * P.p0 k + a * P.p1 k

end Platform

/-- The generator (1) of the birth-death chain on `{0, …, K}` with birth rates `b(k)` (`k < K`) and
death rates `τ(k)` (`k > 0`): `Q(k, k+1) = b(k)`, `Q(k, k−1) = τ(k)`, `Q(k, k) = −(sum of the
off-diagonal entries of row k)`, all other entries `0`. For the platform `b(k) = λ p(k)`. -/
def bdGenerator {K : ℕ} (b tau : Fin (K + 1) → ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  fun k k' =>
    if (k' : ℕ) = k + 1 then b k
    else if (k' : ℕ) + 1 = k then tau k
    else if k' = k then -((if (k : ℕ) < K then b k else 0) + (if 0 < (k : ℕ) then tau k else 0))
    else 0

open Classical in
/-- The steady state distribution of the birth-death chain (1) (p. 10): the unique
`π = (π(0), …, π(K))` with `πQ = 0` and `∑_{k=0}^{K} π(k) = 1`.

**Formalization Note.** The printed normalization `∑_{k=1}^{K} π(k) = 1` is a typo for the sum over
the state space `{0, …, K}`. Under `Platform.Valid` the chain is irreducible on a finite set, so the
solution exists and is unique; the value `0` otherwise is never used. -/
noncomputable def ctmcStationary {K : ℕ} (b tau : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  if h : ∃! π : Fin (K + 1) → ℝ,
      (∀ k', ∑ k, π k * bdGenerator b tau k k' = 0) ∧ ∑ k, π k = 1
  then h.exists.choose else 0

namespace Platform

variable {K : ℕ} (P : Platform K)

/-- `π_z`, the steady state distribution of the global control (`z = 0`) or global treatment
(`z = 1`) chain: generator (1) with `λ p(k)` replaced by `λ p_z(k)`. -/
noncomputable def piZ (z : Bool) : Fin (K + 1) → ℝ :=
  ctmcStationary (fun k => P.lam * P.p z k) P.tau

/-- `π_a`, the steady state distribution of the experiment chain: generator (1) with `λ p(k)`
replaced by `λ q_a(k)` (p. 12). -/
noncomputable def piA (a : ℝ) : Fin (K + 1) → ℝ :=
  ctmcStationary (fun k => P.lam * P.qa a k) P.tau

/-- `ρ_z = ∑_{k=0}^{K} π_z(k) p_z(k)`, the steady state average booking probability (p. 12;
(2) prints the sum from `k = 1`, a typo for the state space `{0, …, K}`). -/
noncomputable def rho (z : Bool) : ℝ := ∑ k, P.piZ z k * P.p z k

/-- (4): the global treatment effect `GTE = ρ₁ − ρ₀`. -/
noncomputable def GTE : ℝ := P.rho true - P.rho false

/-- (7): the average direct effect `ADE_a = ∑_k π_a(k) p₁(k) − ∑_k π_a(k) p₀(k)`. -/
noncomputable def ADE (a : ℝ) : ℝ := ∑ k, P.piA a k * P.p1 k - ∑ k, P.piA a k * P.p0 k

/-! ### Sign-consistent interventions (Definition 3.1, p. 16) -/

/-- Positive intervention: `p₁(k) ≥ p₀(k)` for all `k`. -/
def Positive : Prop := ∀ k, P.p0 k ≤ P.p1 k

/-- Negative intervention: `p₁(k) ≤ p₀(k)` for all `k`. -/
def Negative : Prop := ∀ k, P.p1 k ≤ P.p0 k

/-- Sign-consistent treatment: positive or negative. -/
def SignConsistent : Prop := P.Positive ∨ P.Negative

/-- Strictly positive: positive, with `p₁(k) > p₀(k)` for at least one `k`. -/
def StrictlyPositive : Prop := P.Positive ∧ ∃ k, P.p0 k < P.p1 k

/-- Strictly negative: negative, with `p₁(k) < p₀(k)` for at least one `k`. -/
def StrictlyNegative : Prop := P.Negative ∧ ∃ k, P.p1 k < P.p0 k

/-- Strictly sign-consistent: strictly positive or strictly negative. -/
def StrictlySignConsistent : Prop := P.StrictlyPositive ∨ P.StrictlyNegative

/-! ### Dynamics seen by arriving customers (Appendix B.3, (48)-(50)) -/

/-- The state just after a customer who found `k` booked listings makes booking decision `y`:
`k + y` (capped at `K`; a booking in state `K` has probability `p(K) = 0`). -/
def postState (k : Fin (K + 1)) (y : Bool) : Fin (K + 1) :=
  if y then ⟨min ((k : ℕ) + 1) K, by omega⟩ else k

/-- The interarrival kernel `M = ∫₀^∞ λ e^{−λt} e^{tD} dt = λ(λI − D)⁻¹` of (50), with `D` the pure
death generator of Appendix B.3 (rates `τ(k)`): from `m` booked listings just after a customer, the
next customer finds `k'` booked listings with probability
`M(m, k') = (∏_{κ=k'+1}^{m} τ(κ)/(λ + τ(κ))) · λ/(λ + τ(k'))` for `k' ≤ m` (empty product `= 1`),
and `0` for `k' > m`. -/
noncomputable def interKernel (m k' : Fin (K + 1)) : ℝ :=
  if k' ≤ m then
    (∏ κ ∈ univ.filter (fun κ => k' < κ ∧ κ ≤ m), P.tau κ / (P.lam + P.tau κ)) *
      (P.lam / (P.lam + P.tau k'))
  else 0

/-- (48): the state distribution `ν†` just after the arrival of a customer who sees the state
distribution `ν` and books with probability `q(k)` in state `k`:
`ν†(k) = ν(k)(1 − q(k)) + ν(k − 1) q(k − 1)` for `k > 0`, `ν†(0) = ν(0)(1 − q(0))`. -/
def bookStep (ν q : Fin (K + 1) → ℝ) (k : Fin (K + 1)) : ℝ :=
  if k = 0 then ν 0 * (1 - q 0) else ν k * (1 - q k) + ν (k - 1) * q (k - 1)

/-- (50): the state distribution seen by the next customer, `ν_{i+1} = ∫₀^∞ λe^{−λt} ν_i† e^{tD} dt
= ν_i† M`, when customer `i` sees `ν_i` and has treatment status `z`. -/
noncomputable def stepLaw (z : Bool) (ν : Fin (K + 1) → ℝ) (k' : Fin (K + 1)) : ℝ :=
  ∑ m, bookStep ν (P.p z) m * P.interKernel m k'

/-- The state distribution `ν^Z_i` seen by each customer (22), by the recursion (48)-(50), for a
deterministic assignment sequence `ζ` (`ζ j` = treatment status of the customer with index `j`).
Customers are indexed from `0`: `lawSeen ν₁ ζ i` is the paper's `ν^Z_{i+1}`, the distribution seen by
customer `i + 1`; `lawSeen ν₁ ζ 0 = ν₁` is the first customer's distribution, and
`lawSeen ν₁ ζ (i + 1)` depends only on `ζ 0, …, ζ i`. -/
noncomputable def lawSeen (Q : Platform K) (ν₁ : Fin (K + 1) → ℝ) (ζ : ℕ → Bool) :
    ℕ → Fin (K + 1) → ℝ
  | 0 => ν₁
  | i + 1 => Q.stepLaw (ζ i) (lawSeen Q ν₁ ζ i)

end Platform

/-- Extends an assignment vector `Z ∈ {0,1}^N` to a sequence (by `0` after the `N`-th customer; the
laws `ν^Z_i`, `i ≤ N`, do not depend on the extension). -/
def extendAssign {N : ℕ} (Z : Fin N → Bool) (j : ℕ) : Bool :=
  if h : j < N then Z ⟨j, h⟩ else false

namespace Platform

variable {K : ℕ} (P : Platform K)

/-! ### The law of the first `N` observations -/

/-- The probability of the states `x`, booking outcomes `y` of customers `1, …, N` (indexed
`0, …, N−1`) under a deterministic assignment `Z`, when the first customer sees the state
distribution `ν₁` (Appendix B.3 (48)-(50)): the first customer sees `x₀ ∼ ν₁`; customer `i` books
(`yᵢ = 1`) with probability `p_{Zᵢ}(xᵢ)`; the next customer sees `x_{i+1} ∼ M(xᵢ + yᵢ, ·)`. -/
noncomputable def pathWeight (ν₁ : Fin (K + 1) → ℝ) {N : ℕ} (Z : Fin N → Bool)
    (x : Fin N → Fin (K + 1)) (y : Fin N → Bool) : ℝ :=
  (if h : 0 < N then ν₁ (x ⟨0, h⟩) else 1) *
    (∏ i, bernPmf (P.p (Z i) (x i)) (y i)) *
    ∏ i : Fin N, if h : (i : ℕ) + 1 < N then P.interKernel (postState (x i) (y i)) (x ⟨i + 1, h⟩)
      else 1

/-- The outcome space of the first `N` customers of the experiment: states seen `X_i`, assignments
`Z_i` and booking outcomes `Y_i`. -/
abbrev ExpOutcome (K N : ℕ) := (Fin N → Fin (K + 1)) × (Fin N → Bool) × (Fin N → Bool)

/-- The law of `(X_i, Z_i, Y_i)_{i ≤ N}` in the Bernoulli customer-randomized experiment
(Section 3.2): `Z_i` i.i.d. Bernoulli(`a`), independent of the past, the first customer sees `ν₁`,
and the dynamics of `pathWeight`. -/
noncomputable def expWeight (a : ℝ) (ν₁ : Fin (K + 1) → ℝ) (N : ℕ) (ω : ExpOutcome K N) : ℝ :=
  bernWeight a ω.2.1 * P.pathWeight ν₁ ω.2.1 ω.1 ω.2.2

end Platform

/-- `ĜTE_N` computed from an experiment outcome `(X, Z, Y)`. -/
noncomputable def ExpGTE {K N : ℕ} (ω : Platform.ExpOutcome K N) : ℝ :=
  gteHat ω.2.1 (fun i => zr (ω.2.2 i))

/-- `V̂ar_N` computed from an experiment outcome `(X, Z, Y)`. -/
noncomputable def ExpVar {K N : ℕ} (ω : Platform.ExpOutcome K N) : ℝ :=
  varHat ω.2.1 (fun i => zr (ω.2.2 i))

/-- `T̂_N` computed from an experiment outcome `(X, Z, Y)`. -/
noncomputable def ExpT {K N : ℕ} (ω : Platform.ExpOutcome K N) : ℝ :=
  tStat ω.2.1 (fun i => zr (ω.2.2 i))

namespace Platform

variable {K : ℕ} (P : Platform K)

/-- The false positive probability (16) of the decision rule (15) for sample size `N`:
`FPP_N = P(|T̂_N| > Φ_{α/2})` under the experiment law (with `p₁ = p₀` this is the printed
`P(|T̂_N| > Φ_{α/2} | p₁ = p₀)`). The first expression of (16) omits `|·|`; the decision rule (15)
and the second expression of (16) use `|T̂_N|`. -/
noncomputable def FPP (a α : ℝ) (ν₁ : Fin (K + 1) → ℝ) (N : ℕ) : ℝ :=
  probOf (P.expWeight a ν₁ N) (fun ω => stdNormalUpperQuantile (α / 2) < |ExpT ω|)

/-- `E[ĜTE_N | Z]` for a deterministic assignment `Z` with first-customer distribution `ν₁`
(Section 5.1): the expectation of `ĜTE_N(Z, Y)` under `pathWeight ν₁ Z`. -/
noncomputable def condExpGTE (ν₁ : Fin (K + 1) → ℝ) {N : ℕ} (Z : Fin N → Bool) : ℝ :=
  ∑ x : Fin N → Fin (K + 1), ∑ y : Fin N → Bool,
    P.pathWeight ν₁ Z x y * gteHat Z (fun i => zr (y i))

/-! ### Moments under the stationary start (Section 3.3, (8)-(11)) -/

/-- `m_z = ∑_k π_a(k) p_z(k)`, the mean of `Y₁` given `Z₁ = z` when the first customer sees `π_a`. -/
noncomputable def meanA (a : ℝ) (z : Bool) : ℝ := ∑ k, P.piA a k * P.p z k

/-- (8): `V(z) = ∑_k π_a(k) [p_z(k)(1 − m_z)² + (1 − p_z(k)) m_z²] = Var_{π_a}(Y₁ | Z₁ = z)`. -/
noncomputable def V (a : ℝ) (z : Bool) : ℝ :=
  ∑ k, P.piA a k * (P.p z k * (1 - P.meanA a z) ^ 2 + (1 - P.p z k) * P.meanA a z ^ 2)

/-- The customer-to-customer kernel of the state seen by successive customers when assignments are
i.i.d. Bernoulli(`a`): `T_a(k, k') = ∑_y q_a(k)^y (1 − q_a(k))^{1−y} M(k + y, k')`. -/
noncomputable def custKernel (a : ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  fun k k' => ∑ y : Bool, bernPmf (P.qa a k) y * P.interKernel (postState k y) k'

/-- (9): `C_j(z, z') = E_{π_a}[(Y₁ − m_z)(Y_j − m_{z'}) | Z₁ = z, Z_j = z']` for `j ≥ 2`, the chain
started in `π_a` just before customer 1. By the Markov property it equals
`∑_{k,y} π_a(k) p_z(k)^y (1 − p_z(k))^{1−y} (y − m_z) ∑_{k'} (M(k + y, ·) T_a^{j−2})(k') (p_{z'}(k') − m_{z'})`:
customer 1 sees `k ∼ π_a` and books `y ∼ Bernoulli(p_z(k))`; customers `2, …, j − 1` have
Bernoulli(`a`) assignments; given its state `k'`, `Y_j` has mean `p_{z'}(k')`. -/
noncomputable def C (a : ℝ) (z z' : Bool) (j : ℕ) : ℝ :=
  ∑ k, ∑ y : Bool, P.piA a k * bernPmf (P.p z k) y * (zr y - P.meanA a z) *
    ∑ k', Matrix.vecMul (fun k'' => P.interKernel (postState k y) k'') (P.custKernel a ^ (j - 2)) k' *
      (P.p z' k' - P.meanA a z')

/-- The `j`-th term `C_j(0,0) + C_j(1,1) − C_j(0,1) − C_j(1,0)` of the series in (11). -/
noncomputable def covTerm (a : ℝ) (j : ℕ) : ℝ :=
  P.C a false false j + P.C a true true j - P.C a false true j - P.C a true false j

/-- (11): `σ̃²_a = V(0)/(1 − a) + V(1)/a + 2 ∑_{j>1} [C_j(0,0) + C_j(1,1) − C_j(0,1) − C_j(1,0)]`.
The series is `tsum` over `j ≥ 2`; Theorem 3.1 asserts its summability. -/
noncomputable def sigmaTildeSq (a : ℝ) : ℝ :=
  P.V a false / (1 - a) + P.V a true / a + 2 * ∑' j : ℕ, P.covTerm a (j + 2)

end Platform

end InterferenceDecision


