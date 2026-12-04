-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.dB_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:29:58.997001+00:00
-- url     : https://prove2.me/submissions/2e919554-bd1b-447d-af9f-c702c4545cec

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_bd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolynomialBlockTimesConjDetPower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev blockAlg detbP)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal
variable {n : ℕ}
namespace GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal
theorem _root_.solution (ε : Fin n → Bool) : dB ε ∈ blockAlg ε := (bM ε).det.2
end GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal
