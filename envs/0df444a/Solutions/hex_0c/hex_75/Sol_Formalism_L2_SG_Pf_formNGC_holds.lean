-- Prove2me | solution 1 for Formalism.L2.SG.Pf.formNGC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:23:49.982333+00:00
-- url     : https://prove2.me/submissions/e92a385b-edda-4601-94eb-7bd629b22128

import Mathlib
import Definitions.hex_90.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormRelPf
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Definitions.hex_bb.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCharPfRat
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
import Definitions.hex_ff.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormRelHolds
import Theorems.hex_e9.hex_b1.Thm_Formalism_L2_SG_Pf_formRelC_holds
import Theorems.hex_42.hex_ae.Thm_Formalism_L2_SG_NGVanish_formNGC_of_rel
import Theorems.hex_84.hex_89.Thm_Formalism_L2_SG_Pf_formNGC_of_rel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Formalism.L2.SG.NGVanish.FormNGC := formNGC_of_rel formRelC_holds
end Formalism.L2.SG.Pf
