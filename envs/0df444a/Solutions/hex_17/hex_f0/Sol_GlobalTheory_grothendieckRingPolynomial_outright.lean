-- Prove2me | solution 1 for GlobalTheory.grothendieckRingPolynomial_outright
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T09:47:47.880486+00:00
-- url     : https://prove2.me/submissions/ff095781-4600-4920-a757-19b49a0f6d8f

import Mathlib
import Definitions.hex_01.hex_09.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_LanglandsMultisegmentsOfSeg
import Definitions.hex_d6.hex_54.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Definitions.hex_d7.hex_93.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegmentRepresentation
import Definitions.hex_58.hex_43.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GrothendieckRingPolynomial
import Definitions.hex_4d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrothendieckRingPolynomialOutright
import Theorems.hex_6d.hex_cf.Thm_CompanionTheory_Groth_grothendieckRingPolynomial_of_seg
import Theorems.hex_4d.hex_f2.Thm_CompanionTheory_RgGu_segmentRepresentation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.GrothendieckRingPolynomial :=
  CompanionTheory.Groth.grothendieckRingPolynomial_of_seg CompanionTheory.RgGu.segmentRepresentation
end GlobalTheory
