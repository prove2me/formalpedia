-- Prove2me | solution 1 for GlobalTheory.Harm.coeffForm_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:38:10.530596+00:00
-- url     : https://prove2.me/submissions/37447fb1-81f7-4267-b217-f5f370cd0f23

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_14.hex_81.Thm_GlobalTheory_Harm_coeffForm_smul_map
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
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
variable {F K σ : Type*} [Field F] [CommRing K] [Algebra F K]
namespace GlobalTheory.Harm
theorem _root_.solution (φ : K →ₗ[F] F) (V : Set (MvPolynomial σ F)) {P : MvPolynomial σ K}
    (h : P ∈ Submodule.span K (MvPolynomial.map (algebraMap F K) '' V)) :
    coeffForm φ P ∈ Submodule.span F V := by
  suffices ∀ r : K, coeffForm φ (r • P) ∈ Submodule.span F V by simpa using this 1
  induction h using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨Q, hQ, rfl⟩ := hP
    intro r
    rw [coeffForm_smul_map]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hQ)
  | zero => simp
  | add P Q _ _ hP hQ => intro r; rw [smul_add, map_add]; exact add_mem (hP r) (hQ r)
  | smul s P _ hP => intro r; rw [smul_smul]; exact hP _
end GlobalTheory.Harm
