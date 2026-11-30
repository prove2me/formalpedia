-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.phInt_of_weighted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:13.209338+00:00
-- url     : https://prove2.me/submissions/f57b53cb-adc8-410a-affc-cbb09ed2f794

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_e8.hex_81.Thm_Formalism_L2_SG_WuDecayPf_phInt_of
import Theorems.hex_1c.hex_50.Thm_Formalism_L2_SG_WuDecayPf_coef_integrable_of_weighted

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
theorem _root_.solution (hC : CoefWeighted X) : Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I) :=
  phInt_of X (coef_integrable_of_weighted X hC)
end Formalism.L2.SG.WuDecayPf
