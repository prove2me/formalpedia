-- Prove2me | Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
-- name    : LossyGBS_Sampler
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:45.778398+00:00
-- url     : https://prove2.me/theorems/cee1e569-98b7-5379-bb9a-06524749df7c
-- title:
--   The centered detection-approximation sampler $Q_G$, its trajectories, the potential $\Phi$ and the generator
-- statement:
--   **The sampler $Q_G$.** The sampler stores a real symmetric $2M\times2M$ matrix $K$ (the current state is the centered Gaussian with covariance $I/2+K$) and counts $c\in\mathbb N^M$, starting from $K=K_0$, $c=0$. Write
--   $$F_t(K)=e^{-t}K[I+(1-e^{-t})K]^{-1},\qquad S_K(t)=\det[I+(1-e^{-t})K]^{-1/2},$$
--   $$\lambda_i=\tfrac12\operatorname{Tr}(\Pi_iK),\qquad \Delta_i=\frac{K\Pi_iK}{\lambda_i}.$$
--   At each step the record ends with probability $S_K(\infty)=\det(I+K)^{-1/2}$ and $c$ is output. Otherwise the next click occurs after a waiting time $t$ with $\Pr(\text{no click in }[0,t])=S_K(t)$. The state then flows to $F_t(K)$, an output $i$ is chosen with probability $\lambda_i/\sum_j\lambda_j$, and the Gaussian reset $K\leftarrow K+\Delta_i$, $c_i\leftarrow c_i+1$ is applied. $Q_G$ is the law of the output counts.
--
--   **Trajectories.** The states visited by the sampler are those obtained from $(K_0,0)$ by finitely many flow segments $K\mapsto F_\tau(K)$, $t\mapsto t+\tau$ ($\tau\ge0$) and resets at outputs with $\lambda_i>0$; $t$ is the cumulative fictitious time.
--
--   **Proof quantities.** For $0<\eta<1$: $b=\eta/(1-\eta)$, $Y=K+sP$ with $s=be^{-t}$, and $\Phi=\operatorname{Tr}(YK^2)$. The generator $\mathcal G$ acts on $f(K,s)$ as
--   $$\mathcal Gf(K,s)=\frac{d}{d\tau}\Big|_{\tau=0}f\big(F_\tau(K),se^{-\tau}\big)+\sum_i\lambda_i(K)\,[f(K+\Delta_i,s)-f(K,s)].$$
--   $Y^{-1}$ denotes the inverse on $\operatorname{ran}P$, and $\|Y\|$ the operator norm.
--
--   **Reduced form** (Eq. (S29)). For $K=OXO^T$, with $R_i$ the rows $i$ and $M+i$ of $O$ and $A_i=R_i^TR_i$, the updates are $\lambda_i=\tfrac12\operatorname{Tr}(A_iX)$, $\Delta X_i=XA_iX/\lambda_i$ and $F_t(X)=e^{-t}X[I+(1-e^{-t})X]^{-1}$.
--
--   These definitions are the algorithm of Theorem 2 and the objects of its proof: the relative jump bound, the potential budget, and the click-count estimates.
--
--   **Formalization Note** The waiting time is encoded through its density. Since $-\frac{d}{dt}S_K(t)=S_K(t)\sum_i\lambda_i(F_tK)$, a click at time $t$ in output $i$ has density $S_K(t)\lambda_i(F_tK)$, which is the paper's inversion of $S_K(t)=\xi$ followed by the choice of $i$. The output $n$ needs exactly $|n|$ clicks, so the law is defined by recursion on the number of clicks (`samplerJoint`, which also records the time of the last click). The inverse on $\operatorname{ran}P$ is $(Y+I-P)^{-1}-(I-P)$, and $\|\cdot\|$ is the $\ell^2$ operator norm.
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, p. 3 (Eqs. (9)–(11)); SM p. 2 (PDF 8: Eqs. (S6)–(S7), Sec. SII A), p. 4 (PDF 10: Eqs. (S21)–(S22)), p. 5 (PDF 11: Eq. (S29))

import Mathlib
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup

/-!
# The centered detection-approximation sampler `Q_G`

Lim, arXiv:2610.06526v1, p. 3 (Eqs. (9)–(11)); SM pp. 2–5 (PDF 8–11), Eqs. (S6)–(S8), (S21),
(S22), (S29).

The sampler stores a real symmetric `2M × 2M` matrix `K` (the state is the centered Gaussian with
covariance `Σ = I/2 + K`) and the counts `c ∈ ℕ^M`; it starts from `K = K₀`, `c = 0`.  One step:

* with probability `S_K(∞) = det(I + K)^{−1/2}` (`stopProb`) the record ends and `c` is output;
* otherwise the next click occurs after a waiting time `t > 0` with `Pr(no click in [0, t]) =
  S_K(t) = det[I + (1 − e^{−t})K]^{−1/2}` (`survival`), the matrix evolves by the no-click flow
  `F_t(K) = e^{−t}K[I + (1 − e^{−t})K]^{−1}` (`flow`), output `i` is chosen with probability
  `λ_i/∑_j λ_j`, `λ_i = ½ Tr(Π_i K_t)` (`rate`), and the Gaussian reset `K ← K + ∆_i`,
  `∆_i = K Π_i K / λ_i` (`jump`, `reset`) is applied with `c_i ← c_i + 1`.

The paper draws the waiting time by inverting `S_K(t) = ξ` for `ξ` uniform on `(S_K(∞), 1)`.  Since
`−d/dt S_K(t) = S_K(t) ∑_i λ_i(F_t K)` (because `∑_i Π_i = I`), the joint density of "next click at
time `t` in output `i`" is `S_K(t) λ_i(F_t K)`, which is the form used below.

Every click adds one count, so the output `n` is produced after exactly `∑ᵢ nᵢ` clicks; this makes
`samplerJoint` a recursion on the number of clicks.  `samplerJoint L K s A n` is the probability
that the sampler started from `K` with `L` clicks still to come (the elapsed fictitious time of the
last click so far being `s`) outputs `n` (counts accumulated from now on) and the time of its last
click lies in `A`.
-/

noncomputable section

open scoped ENNReal Matrix
open MeasureTheory

namespace LossyGBS

attribute [local instance] Classical.propDecidable

variable {M N : ℕ}

/-- The no-click flow `F_t(K) = e^{−t} K [I + (1 − e^{−t}) K]^{−1}` (Eq. (S6)), the solution of
`K̇ = −K − K²` (Eq. (9)). -/
def flow (t : ℝ) (K : Cov M) : Cov M :=
  Real.exp (-t) • (K * (1 + (1 - Real.exp (-t)) • K)⁻¹)

/-- `S_K(t) = det[I + (1 − e^{−t})K]^{−1/2}`, the probability of no click during the next interval
of length `t` (Eq. (10), (S6)). -/
def survival (K : Cov M) (t : ℝ) : ℝ :=
  (Matrix.det (1 + (1 - Real.exp (-t)) • K)) ^ (-(1 / 2 : ℝ))

/-- `S_K(∞) = det(I + K)^{−1/2}`, the vacuum probability of the current state: the probability that
the record ends at this step (p. 3; SM p. 2, PDF 8). -/
def stopProb (K : Cov M) : ℝ :=
  (Matrix.det (1 + K)) ^ (-(1 / 2 : ℝ))

/-- The click rate `λ_i = ½ Tr(Π_i K)` of output `i` (Eq. (9), (S7)). -/
def rate (K : Cov M) (i : Fin M) : ℝ :=
  (modeProj i * K).trace / 2

/-- The covariance increment `∆_i = K Π_i K / λ_i` of a photon subtraction in output `i`
(Eq. (9), (S7)). -/
def jump (K : Cov M) (i : Fin M) : Cov M :=
  (rate K i)⁻¹ • (K * modeProj i * K)

/-- The centered Gaussian reset `K ↦ K + ∆_i` after a click in output `i` (Eq. (9), (S7)). -/
def reset (K : Cov M) (i : Fin M) : Cov M :=
  K + jump K i

/-- The joint law of the sampler's output and last-click time, by recursion on the number `L` of
clicks still to come (see the module docstring).  With no click left, the record must end now:
probability `S_K(∞)`, output `0`, last-click time `s`.  Otherwise the next click happens at time
`t > 0` in output `i` with density `S_K(t) λ_i(F_t K)`, after which the state is
`reset (flow t K) i` and one count of output `i` is used up. -/
def samplerJoint : ℕ → Cov M → ℝ → Set ℝ → (Fin M → ℕ) → ℝ≥0∞
  | 0, K, s, A, n =>
      if n = 0 then A.indicator (fun _ => ENNReal.ofReal (stopProb K)) s else 0
  | L + 1, K, s, A, n =>
      ∑ i, if 0 < n i then
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (survival K t * rate (flow t K) i) *
            samplerJoint L (reset (flow t K) i) (s + t) A (n - Pi.single i 1)
      else 0

/-- Total number of counts (clicks) `|n| = ∑ᵢ nᵢ`. -/
def clickCount (n : Fin M → ℕ) : ℕ := ∑ i, n i

/-- The output law of the sampler started from `K` (counts `0`): `n ↦ Pr(output = n)`. -/
def samplerLaw (K : Cov M) (n : Fin M → ℕ) : ℝ≥0∞ :=
  samplerJoint (clickCount n) K 0 Set.univ n

/-- The sampler's output law from `K` as real probabilities. -/
def samplerLawReal (K : Cov M) : (Fin M → ℕ) → ℝ :=
  fun n => (samplerLaw K n).toReal

/-- `Q_G`, the output law on `ℕ^M` of the centered detection-approximation sampler started from
`K₀` (Sec. SII A, SM p. 2, PDF 8; p. 3), as real probabilities. -/
def QG (r η : ℝ) (V : Matrix (Fin M) (Fin N) ℂ) : (Fin M → ℕ) → ℝ :=
  samplerLawReal (initialCov r η V)

/-- The expected total number of clicks `E L = ∑ₙ |n| Pr(output = n)` of the sampler from `K`. -/
def expectedClicks (K : Cov M) : ℝ≥0∞ :=
  ∑' n : Fin M → ℕ, (clickCount n : ℝ≥0∞) * samplerLaw K n

/-- `Pr(L > k)`: probability that the sampler from `K` records more than `k` clicks. -/
def clicksExceedProb (K : Cov M) (k : ℝ) : ℝ≥0∞ :=
  ∑' n : Fin M → ℕ, if k < (clickCount n : ℝ) then samplerLaw K n else 0

/-- `Pr(a click after T)`: probability that some click of the sampler from `K` occurs after
cumulative fictitious time `T` (equivalently, that there is a click and the last one does; the
empty record `n = 0` has no click). -/
def lateClickProb (K : Cov M) (T : ℝ) : ℝ≥0∞ :=
  ∑' n : Fin M → ℕ, if n = 0 then 0 else samplerJoint (clickCount n) K 0 (Set.Ioi T) n

/-- Total mass `∑ₙ Pr(output = n)` of the sampler's output law (equal to `1` iff the record ends
almost surely). -/
def samplerMass (K : Cov M) : ℝ≥0∞ :=
  ∑' n : Fin M → ℕ, samplerLaw K n

/-- The covariance perturbations visited by the sampler started from `K₀`, together with the
cumulative fictitious time `t`: finitely many no-click flow segments of any nonnegative duration
and Gaussian resets at outputs with positive rate ("every candidate trajectory", p. 3, Eq. (12);
SM Sec. SII B). -/
inductive Reachable (K₀ : Cov M) : Cov M → ℝ → Prop
  | init : Reachable K₀ K₀ 0
  | flow {K : Cov M} {t : ℝ} (τ : ℝ) : Reachable K₀ K t → 0 ≤ τ →
      Reachable K₀ (LossyGBS.flow τ K) (t + τ)
  | click {K : Cov M} {t : ℝ} (i : Fin M) : Reachable K₀ K t → 0 < rate K i →
      Reachable K₀ (reset K i) t

/-- The proof shift `b = η/(1 − η)` (Eq. (11), (S8)). -/
def shiftB (η : ℝ) : ℝ := η / (1 - η)

/-- `Y = K + s P` (with `s = b e^{−t}`, Eq. (11), (S8)). -/
def shiftY (V : Matrix (Fin M) (Fin N) ℂ) (s : ℝ) (K : Cov M) : Cov M :=
  K + s • occProj V

/-- The potential `Φ = Tr(Y K²)`, `Y = K + sP` (Eq. (11), (S21)). -/
def phi (V : Matrix (Fin M) (Fin N) ℂ) (s : ℝ) (K : Cov M) : ℝ :=
  (shiftY V s K * K * K).trace

/-- The generator `G` of the `(K, s)` process (p. 4; SM Sec. SII E) acting on `f(K, s)`: the
derivative along the no-click flow `K̇ = −K − K²` together with `ṡ = −s`, plus the jump terms
`∑ᵢ λᵢ(K) [f(K + ∆ᵢ, s) − f(K, s)]`. -/
def generator (f : Cov M → ℝ → ℝ) (K : Cov M) (s : ℝ) : ℝ :=
  deriv (fun τ : ℝ => f (flow τ K) (s * Real.exp (-τ))) 0 +
    ∑ i, rate K i * (f (reset K i) s - f K s)

/-- The inverse on `ran P` of a matrix `Y` supported there (`Y = P Y P`):
`Y⁺ = (Y + (I − P))⁻¹ − (I − P)`.  When `Y` is invertible on `ran P` this is the inverse of the
restriction `Y|_{ran P}`, extended by `0` on `ker P` ("all inverses act on ran P", (S13)). -/
def restrictedInv (P Y : Cov M) : Cov M :=
  (Y + (1 - P))⁻¹ - (1 - P)

/-- The operator (spectral) norm `‖Y‖` of a real matrix, i.e. its largest singular value (p. 4,
Eq. (14)). -/
def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Matrix ι ι ℝ) : ℝ :=
  @Norm.norm _ (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ)).toNorm Y

/-- `R_i ∈ ℝ^{2×2N}`: rows `i` and `M + i` (i.e. `q_i`, `p_i`) of `O` (SM Sec. SII F, PDF 11). -/
def rowPair (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) : Matrix (Fin 2) (Quad N) ℝ :=
  Matrix.of fun a b => realify V (if a = 0 then Sum.inl i else Sum.inr i) b

/-- `A_i = R_iᵀ R_i` (SM Sec. SII F, PDF 11). -/
def reducedProj (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) : Cov N :=
  (rowPair V i)ᵀ * rowPair V i

/-- Reduced rate `λ_i = ½ Tr(A_i X)` (Eq. (S29)). -/
def reducedRate (V : Matrix (Fin M) (Fin N) ℂ) (X : Cov N) (i : Fin M) : ℝ :=
  (reducedProj V i * X).trace / 2

/-- Reduced increment `∆X_i = X A_i X / λ_i` (Eq. (S29)). -/
def reducedJump (V : Matrix (Fin M) (Fin N) ℂ) (X : Cov N) (i : Fin M) : Cov N :=
  (reducedRate V X i)⁻¹ • (X * reducedProj V i * X)

/-- Reduced flow `F_t(X) = e^{−t} X [I + (1 − e^{−t}) X]^{−1}` on `2N × 2N` matrices (Eq. (S29)). -/
def reducedFlow (t : ℝ) (X : Cov N) : Cov N :=
  Real.exp (-t) • (X * (1 + (1 - Real.exp (-t)) • X)⁻¹)

end LossyGBS


