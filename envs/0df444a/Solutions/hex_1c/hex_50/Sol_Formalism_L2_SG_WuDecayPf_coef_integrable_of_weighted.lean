-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.coef_integrable_of_weighted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:31.694302+00:00
-- url     : https://prove2.me/submissions/377f87c2-512c-43cc-a1b5-3aff86b8f82d

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_22.hex_c9.Thm_Formalism_L2_SG_WuDecayPf_continuous_coefV
import Theorems.hex_21.hex_fc.Thm_Formalism_L2_SG_WuDecayPf_one_le_weight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution (hC : CoefWeighted X) : MatrixCoefficientIntegrability X := by
  intro v
  refine ⟨(continuous_coefV X v).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun g => ?_) (hC v)
  calc ‖coefV X v g‖ₑ = ‖coefV X v g‖ₑ * 1 := (mul_one _).symm
    _ ≤ ‖coefV X v g‖ₑ * ENNReal.ofReal (opn (uMat g) ^ N1 X) := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_weight X v g)
end Formalism.L2.SG.WuDecayPf
