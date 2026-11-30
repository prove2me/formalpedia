-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_sig_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:43:55.706053+00:00
-- url     : https://prove2.me/submissions/e5b0b6db-e1f2-4dc4-94de-11c1e406f60c

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
import Definitions.hex_b3.hex_c7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LocalComponentGL
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Theorems.hex_66.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_sigK_eq
import Theorems.hex_86.hex_ed.Thm_Formalism_InvariantFactorPaths_G7_WModel_abv_le_one_iff
import Theorems.hex_7c.hex_2d.Thm_Formalism_InvariantFactorPaths_G7_WModel_abv_le_pow_iff
import Theorems.hex_14.hex_28.Thm_Formalism_InvariantFactorPaths_G7_WModel_abv_sig
import Theorems.hex_11.hex_4a.Thm_Formalism_InvariantFactorPaths_G7_WModel_norm_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (WModel.nf WModel.norm_def WModel.abv_le_one_iff WModel.abv_le_pow_iff)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf
variable (p : ℕ) [hp : Fact p.Prime]
attribute [local instance] sx_charZero
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (a : K0 p) (ha : ‖a‖ ≤ 1) : ‖(sigK p).toRingHom a - a ^ p‖ ≤ (p : ℝ)⁻¹ := by
  rw [sx_sigK_eq, Formalism.InvariantFactorPaths.G7.WModel.norm_def]
  rw [Formalism.InvariantFactorPaths.G7.WModel.norm_def] at ha
  exact Formalism.InvariantFactorPaths.G7.WModel.abv_sig p a ha
end Formalism.MainNotions.FormalGroupSystem.Pf
