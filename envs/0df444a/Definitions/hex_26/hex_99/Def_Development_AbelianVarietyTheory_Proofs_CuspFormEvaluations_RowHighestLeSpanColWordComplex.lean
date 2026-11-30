-- Prove2me | Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T03:24:17.083618+00:00
-- url     : https://prove2.me/theorems/26991e08-14d9-475c-90cf-2cee0af5b6aa
-- title:
--   Row Highest Le Span Col Word Complex
-- statement:
--   Definitions and structural lemmas for Row Highest Le Span Col Word Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/RowHighestLeSpanColWordComplex.lean

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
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
namespace GlobalTheory.Harm
section CoeffForm
variable {F K σ : Type*} [Field F] [CommRing K] [Algebra F K]
noncomputable def coeffForm (φ : K →ₗ[F] F) : MvPolynomial σ K →ₗ[F] MvPolynomial σ F :=
  (TensorProduct.lid F _).toLinearMap ∘ₗ φ.rTensor _ ∘ₗ
    ((algebraTensorAlgEquiv (σ := σ) F K).symm.toLinearEquiv.toLinearMap.restrictScalars F)
variable {T κ : Type*} [Fintype κ] {p q : ℕ}
end CoeffForm
section Words
variable {R S : Type*} [CommRing R] [CommRing S] {T κ : Type*} {p q n : ℕ}
variable [Fintype T] (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
variable (R) in

noncomputable def colWord (w : List (T × Fin n × Fin n)) : Poly R T p q (Fin n) :=
  w.foldr (fun i P => colLie R p q i.1 i.2.1 i.2.2 P) (basePoly R h c c')
variable (K : Type*)
end Words
end GlobalTheory.Harm


