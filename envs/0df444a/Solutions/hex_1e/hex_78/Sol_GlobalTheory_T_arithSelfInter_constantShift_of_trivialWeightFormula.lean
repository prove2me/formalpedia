-- Prove2me | solution 1 for GlobalTheory.T.arithSelfInter_constantShift_of_trivialWeightFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:38:30.429161+00:00
-- url     : https://prove2.me/submissions/212e5fe5-12b9-4dd1-a74a-0b4be4c71c73

import Mathlib
import Definitions.hex_71.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithSelfInterConstantShiftOfTrivialWeightFormul
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_ea.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithSelfInterConstantShiftOfTrivialWeightFormulStatement
import Theorems.hex_b2.hex_57.Thm_GlobalTheory_Published_arShift_of_arChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.ArExists → GlobalTheory.Published.ArChange → GlobalTheory.Published.ArShift := by
  first | exact @GlobalTheory.Published.arShift_of_arChange | exact GlobalTheory.Published.arShift_of_arChange | (intros; apply GlobalTheory.Published.arShift_of_arChange <;> assumption)
end _root_.GlobalTheory.T
