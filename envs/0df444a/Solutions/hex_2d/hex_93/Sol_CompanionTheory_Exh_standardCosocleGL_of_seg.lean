-- Prove2me | solution 1 for CompanionTheory.Exh.standardCosocleGL_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:41:07.981876+00:00
-- url     : https://prove2.me/submissions/4233983d-080f-482c-b3be-c0710f994b4a

import Definitions.hex_ae.hex_ed.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_ExhaustionOfThree
import Definitions.hex_20.hex_43.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EmbeddingMiddleFactorTriple
import Definitions.hex_aa.hex_86.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_LUnlinkedIrrOfSeg
import Definitions.hex_01.hex_09.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_LanglandsMultisegmentsOfSeg
import Theorems.hex_0a.hex_46.Thm_CompanionTheory_Exh_lUnlinkedIrr_of_seg
import Theorems.hex_3f.hex_8f.Thm_CompanionTheory_Exh_standardCosocle_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Exh
namespace CompanionTheory.Exh
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) : GlobalTheory.Published.StandardCosocleGL :=
  standardCosocle_of hZ (lUnlinkedIrr_of_seg hZ)
end CompanionTheory.Exh
