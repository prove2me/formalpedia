-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ratio_le_of_nonneg_b3adb9069f4e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:15:04.665767+00:00
-- url     : https://prove2.me/submissions/acc017a8-7d15-4065-aec1-1ae7b5011390

import Mathlib
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Definitions.hex_f3.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSDensity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
theorem _root_.solution (t S E C : ℝ) (ht : 0 ≤ t + 1) (hE : 0 < E) (hS : 0 < S)
    (hSE : E ≤ C * S) :
    S ^ (-(t + 1)) * E ^ (t + 1) ≤ C ^ (t + 1) := by
  have h1 : E / S ≤ C := (div_le_iff₀ hS).mpr hSE
  have h2 : (E / S) ^ (t + 1) ≤ C ^ (t + 1) := Real.rpow_le_rpow (by positivity) h1 ht
  rw [Real.div_rpow hE.le hS.le, div_eq_mul_inv, ← Real.rpow_neg hS.le, mul_comm] at h2
  exact h2
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
