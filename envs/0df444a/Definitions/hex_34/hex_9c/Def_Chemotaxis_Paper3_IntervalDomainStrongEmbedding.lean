-- Prove2me | Definitions.hex_34.hex_9c.Def_Chemotaxis_Paper3_IntervalDomainStrongEmbedding
-- name    : Chemotaxis_Paper3_IntervalDomainStrongEmbedding
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:31.330961+00:00
-- url     : https://prove2.me/theorems/349cc082-f565-5825-9295-50eac67f1134
-- title:
--   Fractional cosine trace bounds and local radii
-- statement:
--   The value and derivative trace constants $C_0$ and $C_1$ are the square roots of the sums of the reciprocal fractional weights and their derivative-weighted counterparts, respectively. Both are nonnegative, and the derivative trace sum is finite for $\sigma>3/4$. The positivity radius, the $C^1$ envelope, and the local radius are defined by
--   $$
--   r_+=\frac{u_*}{2(1+C_0)},\qquad E=1+C_0+C_1,\qquad r_{\mathrm{loc}}=\min\{r_+,E^{-1}\}.
--   $$
--   The auxiliary inequalities give $E>0$ and $r_{\mathrm{loc}}>0$ when $u_*>0$. The realization condition requires the corresponding pointwise value and first derivative bounds for the physical perturbation on $[0,1]$ in terms of its $X_2^\sigma$ coefficient norm.
--
--   The realization condition connects the coefficient norm to physical traces without introducing a second smallness norm. The local radius both keeps equilibrium segments away from the singular boundary of the scalar powers and gives $E r_{\mathrm{loc}}\le1$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongEmbedding.lean, lines 12-184, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5a.hex_1c.Def_Chemotaxis_Paper3_StrongExponentialStability
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
noncomputable section
/-- Value-trace constant in the coefficient Cauchy-Schwarz estimate. -/
def intervalDomainX2SigmaValueTrace (sigma : ℝ) : ℝ :=
  Real.sqrt (∑' n : ℕ, reciprocalFractionalPowerWeight 1 sigma n)
/-- One-derivative trace constant.  It is finite for `sigma > 3/4`. -/
def intervalDomainX2SigmaDerivativeTrace (sigma : ℝ) : ℝ :=
  Real.sqrt
    (∑' n : ℕ, derivativeReciprocalFractionalPowerWeight 1 sigma n)
theorem intervalDomainX2SigmaValueTrace_nonneg (sigma : ℝ) :
    0 ≤ intervalDomainX2SigmaValueTrace sigma := Real.sqrt_nonneg _
theorem intervalDomainX2SigmaDerivativeTrace_nonneg (sigma : ℝ) :
    0 ≤ intervalDomainX2SigmaDerivativeTrace sigma := Real.sqrt_nonneg _
/-- Uniform radius on which every segment from the positive equilibrium stays
away from the singular power-law boundary.  The added `1` avoids a spurious
case split if the trace constant vanishes. -/
def intervalDomainX2SigmaPositivityRadius (sigma uStar : ℝ) : ℝ :=
  uStar / (2 * (1 + intervalDomainX2SigmaValueTrace sigma))
def intervalDomainX2SigmaC1Envelope (sigma : ℝ) : ℝ :=
  1 + intervalDomainX2SigmaValueTrace sigma +
    intervalDomainX2SigmaDerivativeTrace sigma
theorem intervalDomainX2SigmaC1Envelope_pos (sigma : ℝ) :
    0 < intervalDomainX2SigmaC1Envelope sigma := by
  unfold intervalDomainX2SigmaC1Envelope
  linarith [intervalDomainX2SigmaValueTrace_nonneg sigma,
    intervalDomainX2SigmaDerivativeTrace_nonneg sigma]
/-- The local Nemytskii radius simultaneously preserves positivity and makes
the common `C¹` envelope at most one. -/
def intervalDomainX2SigmaLocalNemytskiiRadius (sigma uStar : ℝ) : ℝ :=
  min (intervalDomainX2SigmaPositivityRadius sigma uStar)
    (1 / intervalDomainX2SigmaC1Envelope sigma)
theorem intervalDomainX2SigmaLocalNemytskiiRadius_pos
    {sigma uStar : ℝ} (huStar : 0 < uStar) :
    0 < intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar := by
  unfold intervalDomainX2SigmaLocalNemytskiiRadius
  exact lt_min
    (by
      unfold intervalDomainX2SigmaPositivityRadius
      exact div_pos huStar (mul_pos (by norm_num)
        (by linarith [intervalDomainX2SigmaValueTrace_nonneg sigma])))
    (one_div_pos.mpr (intervalDomainX2SigmaC1Envelope_pos sigma))
/-- A physical profile realizes its coefficient `X_2^sigma` element with the
standard value and derivative trace bounds.  This representation condition is
part of the concrete realization of the abstract fractional domain; it is not
an additional smallness norm. -/
structure IntervalDomainX2SigmaRealizationBounds
    (sigma uStar : ℝ) (w : intervalDomainPoint → ℝ) : Prop where
  value_bound : ∀ x : intervalDomainPoint,
    |w x - uStar| ≤
      intervalDomainX2SigmaValueTrace sigma *
        intervalDomainX2SigmaDistance sigma uStar w
  gradient_bound : ∀ x : intervalDomainPoint,
    intervalDomain.gradNorm (fun y => w y - uStar) x ≤
      intervalDomainX2SigmaDerivativeTrace sigma *
      intervalDomainX2SigmaDistance sigma uStar w
end
end Chemotaxis.Paper3
end


