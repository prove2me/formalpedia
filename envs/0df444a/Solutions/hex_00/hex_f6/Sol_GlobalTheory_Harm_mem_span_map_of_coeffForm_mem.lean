-- Prove2me | solution 1 for GlobalTheory.Harm.mem_span_map_of_coeffForm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:30:35.352196+00:00
-- url     : https://prove2.me/submissions/91d00493-d2bb-47c1-aaee-e82f58a1830d

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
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
theorem _root_.solution (V : Set (MvPolynomial σ F)) {P : MvPolynomial σ K}
    (h : ∀ φ : K →ₗ[F] F, coeffForm φ P ∈ V) :
    P ∈ Submodule.span K (MvPolynomial.map (algebraMap F K) '' V) := by
  classical
  let b := Module.Basis.ofVectorSpace F K
  let x := TensorProduct.equivFinsuppOfBasisLeft b ((algebraTensorAlgEquiv F K).symm P)
  have hx (i) : x i = coeffForm (b.coord i) P := TensorProduct.equivFinsuppOfBasisLeft_apply b _ i
  have e : P = algebraTensorAlgEquiv F K ((TensorProduct.equivFinsuppOfBasisLeft b).symm x) := by
    simp [x]
  rw [e, TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [algebraTensorAlgEquiv_tmul, hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)
end GlobalTheory.Harm
