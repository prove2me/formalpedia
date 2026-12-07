-- Prove2me | solution 1 for GlobalTheory.HSShort.bertiniNumberField_of_hilbertSamuel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:33:39.45633+00:00
-- url     : https://prove2.me/submissions/864d6561-8421-4792-a88e-bd8812e7a6d7

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_14.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniSimpleZerosGenericSectionsStatement
import Definitions.hex_09.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniNumberFieldOfHilbertSamuel
import Theorems.hex_44.hex_10.Thm_GlobalTheory_HSShort_bertiniNF_of_bertini
import Theorems.hex_bf.hex_6d.Thm_GlobalTheory_T_bertini_simple_zeros_generic_sections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSShort
namespace GlobalTheory.HSShort
theorem _root_.solution : GlobalTheory.HSCore.Quoted → BertiniNF :=
  fun hq => bertiniNF_of_bertini (GlobalTheory.T.bertini_simple_zeros_generic_sections hq)
end GlobalTheory.HSShort
