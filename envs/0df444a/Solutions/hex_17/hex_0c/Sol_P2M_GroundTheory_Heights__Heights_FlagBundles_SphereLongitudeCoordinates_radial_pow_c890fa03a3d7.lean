-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_radial_pow_c890fa03a3d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:44:16.335817+00:00
-- url     : https://prove2.me/submissions/0633a6b8-6700-4776-b917-292f9a0ef798

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SphereLongitudeCoordinates
theorem _root_.solution {w : ℝ} (hw : 0 < w) :
    ∫⁻ ρ in Ioo 0 w, ENNReal.ofReal (ρ ^ 2 / w ^ 3) = 3⁻¹ := by
  have hint : IntegrableOn (fun ρ : ℝ => ρ ^ 2 / w ^ 3) (Ioo 0 w) :=
    ((continuous_pow 2).div_const _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ρ => by positivity), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hw.le, intervalIntegral.integral_div, integral_pow]
  have : ((w ^ (2 + 1) - 0 ^ (2 + 1)) / (((2 : ℕ) : ℝ) + 1) / w ^ 3 : ℝ) = 3⁻¹ := by
    push_cast; field_simp; ring
  rw [this, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num
end SphereLongitudeCoordinates
end GroundTheory.Heights₂.Heights.FlagBundles
