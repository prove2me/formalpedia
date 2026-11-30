-- Prove2me | solution 1 for Formalism.L2.SG.SplitPrimeNormLemmas.settingExists_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:04.474434+00:00
-- url     : https://prove2.me/submissions/61dd743f-2221-46bc-9a7c-8cde9e8421a0

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Theorems.hex_e9.hex_8d.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_settingExists_of_steps
import Theorems.hex_84.hex_af.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_wExists_of_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
namespace Formalism.L2.SG.SplitPrimeNormLemmas
theorem _root_.solution (D : D7) (hB : BesselNVGap) (hC : CoefWeightedLoc) (hW : WlocExists)
    (hG : GapBigOfGapHyp D) (hF : WFromLoc D) (h1 : InstExists D) (h2 : LatExists D) (h3 : PsiExists D)
    (h4 : RefExists D) (h5 : XuExists D) (h6 : BunExists D) (h7 : PiExists D) (h8 : MuExists D)
    (h10 : MExists D) : Formalism.L2.SG.ConcreteSettingExists.ConcreteSettingExists D :=
  settingExists_of_steps D hC h1 h2 h3 h4 h5 h6 h7 h8 (wExists_of_loc D hF hB hC hW hG) h10
end Formalism.L2.SG.SplitPrimeNormLemmas
