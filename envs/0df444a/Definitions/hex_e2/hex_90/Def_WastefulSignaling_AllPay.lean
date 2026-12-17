-- Prove2me | Definitions.hex_e2.hex_90.Def_WastefulSignaling_AllPay
-- name    : WastefulSignaling_AllPay
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:37.956532+00:00
-- url     : https://prove2.me/theorems/e290c76f-e0b2-5bad-82c8-dc525c021c0c
-- title:
--   Values and reward schedule of the all-pay representation
-- statement:
--   $v(\theta)=1/S(\theta)$ ($v(0)=0$ if $S(0)=\infty$). For bounded $B$ with $\sup B$ normalised to 1, the reward schedule $x=B\circ v^{-1}$ is extended to a CDF on $\mathbb R$: `rewardCDF θ̄ B S u` $=\sup(\{0\}\cup\{B(\theta)/\sup_\Theta B:\theta\in\Theta,\ v(\theta)\le u\})$. The payment is $b(\theta)=D(A(\theta))$ and type $\theta$'s rescaled problem (23) maximises $v(\theta)B(\hat\theta)-b(\hat\theta)$ (`paymentOf`, `rescaledPayoff`); for $N\ge2$ the value distribution (26) is $G=x^{1/(N-1)}$ (`valueCDF`).
--
--   **Formalization Note** On the range of $v$ this is $x$; it is $0$ below and $1$ above the range. Dividing by $\sup_\Theta B$ builds in the paper's normalisation (a rescaling of stakes).
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Appendix F, pp. 31–32 (PDF pp. 32–33)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1

open Set
open scoped ENNReal

namespace WastefulSignaling

/-!
# Values and the reward schedule of the all-pay auction representation

Frankel and Kartik, *How Wasteful is Signaling?*, arXiv:2601.14454v3, Appendix F,
pp. 31–33 (PDF pp. 32–34).

Under multiplicative costs, `v(θ) = 1/S(θ)` (with `v(0) = 1/∞ = 0` when `S(0) = ∞`, footnote 27).
For a bounded benefit normalised so that `sup B = 1`, the reward schedule is `x = B ∘ v⁻¹`
(strictly increasing on the range of `v`, `x(v(0)) = 0`, `sup x = 1`), and `G = x^{1/(N−1)}` is a
CDF on the range of `v` (26).

**Formalization Note.**
* `valueOf S θ = (S θ)⁻¹` computed in `ℝ≥0∞` and then made real, so `valueOf S 0 = 0` when
  `S 0 = ∞`.
* `rewardCDF θ̄ B S u = sup ({0} ∪ {B(θ)/sup_Θ B : θ ∈ Θ, v(θ) ≤ u})` extends
  `x = (B/sup B) ∘ v⁻¹` from the range of `v` to all of `ℝ` as a CDF: on the range of `v` it equals
  `x` (`v` and `B` are strictly increasing), it is `0` below the range and `1` above it. The
  normalisation `sup B = 1` of p. 32 is built in by dividing by `sup_Θ B` (a rescaling of stakes,
  which does not affect waste by Theorem 1). The set is nonempty and, for bounded `B`, bounded
  above by `1`.
* `paymentOf D A θ = b(θ) = D(A(θ))` and `rescaledPayoff` is the objective of (23);
  `valueCDF θ̄ B S N = rewardCDF^{1/(N−1)}` is the CDF `G` of (26) (real power of a value in
  `[0, 1]`; it is used with `N ≥ 2`).
-/

/-- The value `v(θ) = 1/S(θ)` of type `θ` (p. 31), with `v(0) = 0` if `S(0) = ∞`. -/
noncomputable def valueOf (S : ℝ → ℝ≥0∞) (θ : ℝ) : ℝ := ((S θ)⁻¹).toReal

/-- The reward schedule `x = B ∘ v⁻¹` (with `sup B` normalised to `1`) as a CDF on `ℝ`
(Remark 3 and p. 32). -/
noncomputable def rewardCDF (θbar : ℝ≥0∞) (B : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (u : ℝ) : ℝ :=
  sSup ({0} ∪ (fun θ => B θ / sSup (B '' typeSpace θbar)) ''
    {θ | θ ∈ typeSpace θbar ∧ valueOf S θ ≤ u})

/-- The payment `b(θ) = D(A(θ))` of type `θ` (p. 31): the separating action measured in
difficulty units. -/
noncomputable def paymentOf (D A : ℝ → ℝ) (θ : ℝ) : ℝ := D (A θ)

/-- Type `θ`'s rescaled payoff (23) from mimicking type `θ̂` (p. 31, stakes normalised to
`s = 1`): `v(θ) B(θ̂) − b(θ̂)`. -/
noncomputable def rescaledPayoff (B D A : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (θ θhat : ℝ) : ℝ :=
  valueOf S θ * B θhat - paymentOf D A θhat

/-- The value distribution `G = x^{1/(N−1)}` of (26) (p. 32), as a CDF on `ℝ`. -/
noncomputable def valueCDF (θbar : ℝ≥0∞) (B : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (N : ℕ) (u : ℝ) : ℝ :=
  rewardCDF θbar B S u ^ (1 / ((N : ℝ) - 1))

end WastefulSignaling


