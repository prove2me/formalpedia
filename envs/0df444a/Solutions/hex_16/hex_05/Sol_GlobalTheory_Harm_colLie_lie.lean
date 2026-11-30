-- Prove2me | solution 1 for GlobalTheory.Harm.colLie_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:30:01.202876+00:00
-- url     : https://prove2.me/submissions/8f803704-0682-47d2-adfc-b022a14da0d4

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_Capelli_mixedOp_apply
import Theorems.hex_36.hex_80.Thm_GlobalTheory_Capelli_mixedOp_lie
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_5a.hex_76.Thm_GlobalTheory_Harm_colLie_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial Matrix TensorProduct
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T κ : Type*} {p q n : ℕ}
namespace GlobalTheory.Harm
theorem _root_.solution [DecidableEq κ] (t : T) (i j k l : κ) :
    colLie R p q t i j * colLie R p q t k l - colLie R p q t k l * colLie R p q t i j =
      (if j = k then colLie R p q t i l else 0) - (if l = i then colLie R p q t k j else 0) := by
  have e (k l : κ) : colLie R p q t k l = Capelli.mixedOp R (fun w : Fin p × κ => xVar t w.1 w.2)
      (fun w : Fin q × κ => yVar t w.1 w.2) k l :=
    LinearMap.ext fun P => by rw [colLie_apply, Capelli.mixedOp_apply]
  simp only [e]
  exact Capelli.mixedOp_lie _ (fun u w e => by simpa [Prod.ext_iff] using e) _
    (fun u w e => by simpa [Prod.ext_iff] using e) (fun u w => by simp) i j k l
end GlobalTheory.Harm
