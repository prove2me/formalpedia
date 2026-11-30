-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.sum_dualInt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:06:43.384563+00:00
-- url     : https://prove2.me/submissions/2b3b8571-c1e3-456c-872f-d9af08df1848

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Theorems.hex_1e.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_trace_dualInt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution : ∑ k, dualInt E k * integralBasis E k = 1 := by
  classical
  rw [← sub_eq_zero]
  apply (traceForm_nondegenerate ℚ E).1
  intro y
  rw [Algebra.traceForm_apply, sub_mul, one_mul, map_sub, sub_eq_zero, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (integralBasis E) y, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_assoc, mul_comm _ y]
  generalize y * integralBasis E k = z
  conv_lhs => rw [← (integralBasis E).sum_repr z]
  simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, trace_dualInt]
  simp
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
