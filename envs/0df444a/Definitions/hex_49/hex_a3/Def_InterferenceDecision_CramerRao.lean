-- Prove2me | Definitions.hex_49.hex_a3.Def_InterferenceDecision_CramerRao
-- name    : InterferenceDecision_CramerRao
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:21.827909+00:00
-- url     : https://prove2.me/theorems/49a37213-cbdd-5f49-95fc-d32565bac604
-- title:
--   The arrival chain on (k, y), its value function, the Cramér-Rao quantity σ²_UB (38) and the scaled family of Theorem 5.3
-- statement:
--   **Arrival chain** (Appendix A.4, p. 53; proof of Lemma A.1, p. 57). States $x=(k,y)\in\{0,\dots,K\}\times\{0,1\}$: the state $k$ seen by a customer and their booking $y$. With booking probability $q$: $P((k,y),(k',y'))=M(k+y,k')\,q(k')^{y'}(1-q(k'))^{1-y'}$. $P(\cdot|z)$ uses $q=p_z$. Steady state laws $\varphi_z(k,y)=\pi_z(k)p_z(k)^y(1-p_z(k))^{1-y}$ and $\varphi_a(k,y)=\pi_a(k)q_a(k)^y(1-q_a(k))^{1-y}$ (PASTA). Reward $g(k,y)=y$; $\rho_z=\sum_x\varphi_z(x)g(x)=\sum_k\pi_z(k)p_z(k)$.
--
--   **Value function** (39), p. 52: $v(\cdot|z)=(I-P_z+\Phi_z)^{-1}(g-\rho_ze)$, $\Phi_z$ the matrix with $\varphi_z$ in every row; it solves Poisson's equation $v(x|z)=g(x)-\rho_z+\sum_{x'}P(x,x'|z)v(x'|z)$ with $\sum_x\varphi_z(x)v(x|z)=0$.
--
--   **Cramér-Rao quantity** (38), Appendix A.4, p. 54:
--   $$\sigma^2_{UB}=\frac1a\sum_{x,x'}\frac{\varphi_1(x)^2}{\varphi_a(x)}P(x,x'|1)\big(v(x'|1)-v(x|1)+g(x)-\rho_1\big)^2+\frac1{1-a}\sum_{x,x'}\frac{\varphi_0(x)^2}{\varphi_a(x)}P(x,x'|0)\big(v(x'|0)-v(x|0)+g(x)-\rho_0\big)^2 .$$
--
--   **Scaled family** (Theorem 5.3, p. 28). $\lambda^{(K)}=K\bar\lambda$, $\tau^{(K)}(x)=K\bar\tau(x/K)$, $p_z^{(K)}(x)=\bar p_z(x/K)$, $x=0,\dots,K$.
--
--   **Formalization Note.** $\sigma^2_{UB}$ is the explicit quantity (38); the inequality $N\,Var(\hat\theta_N)\ge\sigma^2_{UB}$ for unbiased estimators is Theorem A.4, quoted from [14] and not formalized. The state $(K,1)$ has probability $0$ ($p(K)=0$); its row is that of $(K,0)$ (a booking in state $K$ leaves the state at $K$), which changes neither $\varphi$ nor $v$ on the other states. Summands of (38) with $\varphi_a(x)=0$ also have $\varphi_z(x)=0$ and are $0$ (Lean's $0/0=0$). $I-P_z+\Phi_z$ is invertible (one recurrent class); Lean's inverse of a singular matrix ($0$) never occurs. The stray parenthesis in the second term of (38) is removed.
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, §5.2, Appendix A.3-A.4, pp. 27-28, 51-57

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open Finset Matrix

/-!
# The arrival chain, its value function and the Cramér-Rao quantity `σ²_UB`

arXiv:2410.06580v4, Section 5.2 (pp. 27-28), Appendix A.3 ((38)-(39), pp. 51-52) and Appendix A.4
(pp. 53-57); the mean-field scaled family of Theorem 5.3 (p. 28).
-/

namespace InterferenceDecision

namespace Platform

variable {K : ℕ} (P : Platform K)

/-- The states `x = (k, y)` of the arrival chain (Appendix A.4): `k` = number of booked listings seen
by a customer, `y` = their booking outcome. -/
abbrev ArrState (K : ℕ) := Fin (K + 1) × Bool

/-- The transition matrix of the arrival chain `S_i = (X⁻_{T(i)}, Y_i)` when every customer books
with probability `q(k)` in state `k` (Appendix A.4, p. 53, and the proof of Lemma A.1, p. 57):
`P((k, y), (k', y')) = M(k + y, k') · q(k')^{y'} (1 − q(k'))^{1−y'}`, with `M` the interarrival kernel.
The state `(K, 1)` has probability `0` under every law that can occur (`p(K) = 0`); its row is the
row of `(K, 0)` (`postState` caps `K + 1` at `K`). Global control/treatment: `q = p_z`; the
experiment chain: `q = q_a`. -/
noncomputable def arrKernel (q : Fin (K + 1) → ℝ) : Matrix (ArrState K) (ArrState K) ℝ :=
  fun x x' => P.interKernel (postState x.1 x.2) x'.1 * bernPmf (q x'.1) x'.2

/-- The steady state law of the arrival chain (Appendix A.4, PASTA):
`φ(k, y) = π(k) q(k)^y (1 − q(k))^{1−y}`, for the CTMC stationary law `π` and booking probability `q`.
`φ_z` uses `(π_z, p_z)`, `φ_a` uses `(π_a, q_a)`. -/
def arrPhi (π q : Fin (K + 1) → ℝ) (x : ArrState K) : ℝ := π x.1 * bernPmf (q x.1) x.2

/-- The reward `g(k, y) = y` of the arrival chain (the booking outcome). -/
def arrReward (x : ArrState K) : ℝ := zr x.2

/-- The value function (39) of a chain with transition matrix `Pm`, steady state law `φ` and average
reward `ρ`, for the reward `g(k, y) = y`, written with the fundamental matrix (Appendix A.3, p. 52):
`v = (I − P + Φ)⁻¹ (g − ρ e)`, `Φ` the matrix with `φ` on every row. It solves Poisson's equation
`v(x) = g(x) − ρ + ∑_{x'} P(x, x') v(x')` with `∑_x φ(x) v(x) = 0`.

**Formalization Note.** `(I − P + Φ)` is invertible for the arrival chains (one recurrent class);
Lean's `Matrix.inv` would return `0` for a singular matrix, a case that does not occur. -/
noncomputable def valueFn (Pm : Matrix (ArrState K) (ArrState K) ℝ) (φ : ArrState K → ℝ) (ρ : ℝ) :
    ArrState K → ℝ :=
  (1 - Pm + Matrix.of (fun (_ : ArrState K) x' => φ x'))⁻¹ *ᵥ (fun x => arrReward x - ρ)

/-- `P(·|z)`, the arrival chain of the global control (`z = 0`) or global treatment (`z = 1`)
system. -/
noncomputable def arrP (z : Bool) : Matrix (ArrState K) (ArrState K) ℝ := P.arrKernel (P.p z)

/-- `φ_z(k, y) = π_z(k) p_z(k)^y (1 − p_z(k))^{1−y}`. -/
noncomputable def phiZ (z : Bool) : ArrState K → ℝ := arrPhi (P.piZ z) (P.p z)

/-- `φ_a(k, y) = π_a(k) q_a(k)^y (1 − q_a(k))^{1−y}`. -/
noncomputable def phiA (a : ℝ) : ArrState K → ℝ := arrPhi (P.piA a) (P.qa a)

/-- `v(·|z)`, the value function (39) of the global system `z` for the reward `g(k, y) = y`, with
`ρ_z = ∑_x φ_z(x) g(x) = ∑_k π_z(k) p_z(k)`. -/
noncomputable def v (z : Bool) : ArrState K → ℝ := valueFn (P.arrP z) (P.phiZ z) (P.rho z)

/-- (38) for the platform (Appendix A.4, p. 54): the Cramér-Rao quantity
`σ²_UB = (1/a) ∑_{x,x'} φ₁(x)²/φ_a(x) P(x, x'|1) (v(x'|1) − v(x|1) + g(x) − ρ₁)²
       + (1/(1−a)) ∑_{x,x'} φ₀(x)²/φ_a(x) P(x, x'|0) (v(x'|0) − v(x|0) + g(x) − ρ₀)²`
(the stray parenthesis of (38) removed). Summands with `φ_a(x) = 0` have `φ_z(x) = 0` as well and are
`0` (Lean's `0 / 0 = 0`). -/
noncomputable def sigmaUB (a : ℝ) : ℝ :=
  (1 / a) * ∑ x, ∑ x', P.phiZ true x ^ 2 / P.phiA a x * P.arrP true x x' *
      (P.v true x' - P.v true x + arrReward x - P.rho true) ^ 2 +
    (1 / (1 - a)) * ∑ x, ∑ x', P.phiZ false x ^ 2 / P.phiA a x * P.arrP false x x' *
      (P.v false x' - P.v false x + arrReward x - P.rho false) ^ 2

end Platform

/-- The state `min(n, K)` of `{0, …, K}` (used with `n ≤ K` only). -/
def stateOf (K n : ℕ) : Fin (K + 1) := ⟨min n K, by omega⟩

/-- `v(n, y | z)`: the value function `v(·|z)` of the platform `P` at the arrival-chain state
`(n, y)`, `n ≤ K` (read `min(n, K)`). -/
noncomputable def Platform.vAt {K : ℕ} (P : Platform K) (z : Bool) (n : ℕ) (y : Bool) : ℝ :=
  P.v z (stateOf K n, y)

/-- The `K`-th system of the mean-field scaled family of Theorem 5.3 (p. 28): `λ^{(K)} = K λ̄`,
`τ^{(K)}(x) = K τ̄(x/K)` and `p_z^{(K)}(x) = p̄_z(x/K)` for `x = 0, …, K`. -/
noncomputable def scaledPlatform (K : ℕ) (lb : ℝ) (pb0 pb1 tb : ℝ → ℝ) : Platform K where
  lam := K * lb
  p0 := fun x => pb0 ((x : ℝ) / K)
  p1 := fun x => pb1 ((x : ℝ) / K)
  tau := fun x => K * tb ((x : ℝ) / K)

end InterferenceDecision


