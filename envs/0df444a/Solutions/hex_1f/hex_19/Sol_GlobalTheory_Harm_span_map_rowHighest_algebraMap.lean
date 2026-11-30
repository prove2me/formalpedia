-- Prove2me | solution 1 for GlobalTheory.Harm.span_map_rowHighest_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:12:21.9535+00:00
-- url     : https://prove2.me/submissions/926ce3dd-21f4-41ca-9055-76e11b9be200

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_00.hex_f6.Thm_GlobalTheory_Harm_mem_span_map_of_coeffForm_mem
import Theorems.hex_ad.hex_3a.Thm_GlobalTheory_Harm_coeffForm_mem_rowHighest
import Theorems.hex_31.hex_db.Thm_GlobalTheory_Harm_map_mem_rowHighest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix TensorProduct
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {F K σ : Type*} [Field F] [CommRing K] [Algebra F K]
variable {T κ : Type*} [Fintype κ] {p q : ℕ}
namespace GlobalTheory.Harm
theorem _root_.solution (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) :
    Submodule.span K (MvPolynomial.map (algebraMap F K) ''
      (rowHighest (κ := κ) F c c' : Set (Poly F T p q κ))) = rowHighest K c c' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨P, hP, rfl⟩; exact map_mem_rowHighest _ hP))
    fun _ hP => mem_span_map_of_coeffForm_mem _ fun φ => coeffForm_mem_rowHighest φ hP
end GlobalTheory.Harm
