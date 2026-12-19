-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.LDual.langlandsDataDualGL_of_cosocle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:37:52.746499+00:00
-- url     : https://prove2.me/submissions/1f08ceab-3333-4933-aa64-7ae93af9a890

import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideRest
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExistsClassIsLSeg
import Definitions.hex_3f.hex_e1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExhaustionOfThree
import Definitions.hex_b1.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_MultiProdCompInvTranspose
import Definitions.hex_26.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LanglandsDataDualGLOfCosocle
import Theorems.hex_d2.hex_32.Thm_PositivityTheory_Pf1_LocalLanglands_LDual_langlandsDataDualGL_of_clauses
import Theorems.hex_0f.hex_62.Thm_PositivityTheory_Pf1_LDual2_langlandsDataDualGL_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.LDual
namespace PositivityTheory.Pf1.LocalLanglands.LDual
theorem _root_.solution (hS : GlobalTheory.Published.StandardCosocleGL) : GlobalTheory.Published.LanglandsDataDualGL :=
  langlandsDataDualGL_of_clauses hS PositivityTheory.Pf1.LDual2.langlandsDataDualGL_dual
end PositivityTheory.Pf1.LocalLanglands.LDual
