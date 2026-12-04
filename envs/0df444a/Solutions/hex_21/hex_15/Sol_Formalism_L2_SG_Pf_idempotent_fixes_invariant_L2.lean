-- Prove2me | solution 1 for Formalism.L2.SG.Pf.idempotent_fixes_invariant_L2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:29:51.623178+00:00
-- url     : https://prove2.me/submissions/b597adfe-4099-45c3-8ff9-0d30c6fd95a5

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_SG_Pf_InHHLeaf_fix_of
import Theorems.hex_d2.hex_59.Thm_Formalism_L2_SG_Pf_muf_right
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_32.hex_f9.Thm_Formalism_L2_SG_Pf_gf_secondCountable
import Theorems.hex_08.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_rr_FD_of
import Theorems.hex_b7.hex_05.Thm_Formalism_MainNotions_LeviCoordinates_rr_IsReg_of
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_be.hex_d3.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_right
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_sigmaFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D)
open MeasureTheory Formalism.MainNotions.LeviCoordinates
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : IdempotentFixesInvariantL2 X := by
  intro f hf hinv hm hfix
  have := X.B.sf
  have := X.B.haar
  have := gf_secondCountable X.B.I
  have := muf_right X
  have := rr_muA_sigmaFinite X.B.I X.B.μf
  have := rr_muA_left X.B.I X.B.μf
  have := rr_muA_right X.B.I X.B.μf
  exact InHHLeaf.fix_of (rr_FD_of X.B.I X.B.μf X.B.fund X.B.fund_spec) (fun g => ((1 : X.B.I.Ginf), g))
    (measurable_const.prodMk measurable_id) X.B.Re_spec.1 (rr_IsReg_of X.B.I X.B.μf X.B.fund X.B.R X.B.R_spec)
    X.B.Re X.B.Re_spec.2 f hf hinv hm hfix
end Formalism.L2.SG.Pf
