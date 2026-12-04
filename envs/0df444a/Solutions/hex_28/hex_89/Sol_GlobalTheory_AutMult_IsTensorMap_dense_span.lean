-- Prove2me | solution 1 for GlobalTheory.AutMult.IsTensorMap.dense_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:23:43.708175+00:00
-- url     : https://prove2.me/submissions/2cd31272-41a8-41a1-8292-e8142a5d412f

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_b1.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ToContinuousLinearMapMemHomIn
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.CuspMult GlobalTheory.SmallThetaModules UniformSpace Filter
open Formalism.MainNotions.KudlaSiegelWeil (Restr)
open scoped InnerProductSpace ComplexConjugate TensorProduct
open GlobalTheory GlobalTheory.AutMult
variable {G G₁ G₂ H H₁ H₂ : Type} [Group G] [Group G₁] [Group G₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable {p₁ : G →* G₁} {p₂ : G →* G₂} {π₁ : G₁ →* (H₁ →L[ℂ] H₁)} {π₂ : G₂ →* (H₂ →L[ℂ] H₂)} {π : G →* (H →L[ℂ] H)}
  {J : H₁ ⊗[ℂ] H₂ →ₗᵢ[ℂ] H}
namespace GlobalTheory.AutMult
namespace IsTensorMap
theorem _root_.solution (h : IsTensorMap p₁ p₂ π₁ π₂ π J) :
    (Submodule.span ℂ {v | ∃ x y, v = J (x ⊗ₜ y)}).topologicalClosure = ⊤ :=
  eq_top_iff.2 fun v _ => closure_mono (s := Set.range J) (by
    rintro _ ⟨a, rfl⟩
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul x y => exact Submodule.subset_span ⟨x, y, rfl⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb) (h.1 v)
end IsTensorMap
end GlobalTheory.AutMult
