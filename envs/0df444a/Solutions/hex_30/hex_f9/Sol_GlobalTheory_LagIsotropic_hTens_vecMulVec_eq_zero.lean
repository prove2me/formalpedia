-- Prove2me | solution 1 for GlobalTheory.LagIsotropic.hTens_vecMulVec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:40:50.044644+00:00
-- url     : https://prove2.me/submissions/d6cd0a36-c073-4988-8298-5b7576e85731

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SympVecMulVecXEqZero
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
open GlobalTheory GlobalTheory.LagIsotropic
namespace GlobalTheory.LagIsotropic
theorem _root_.solution {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A)
    {α β : Type} [Fintype α] [Fintype β] (JA : Matrix α α A) (JB : Matrix β β A) (a b : α → A) (x : β → A)
    (hx : ∑ j, ∑ l, x j * JB j l * c (x l) = 0) :
    ∑ i, ∑ j, ∑ k, ∑ l, Matrix.vecMulVec a x i j * JA i k * JB j l * c (Matrix.vecMulVec b x k l) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ∑ j, ∑ l, Matrix.vecMulVec a x i j * JA i k * JB j l * c (Matrix.vecMulVec b x k l)
      = (a i * JA i k * c (b k)) * ∑ j, ∑ l, x j * JB j l * c (x l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, map_mul]
    ring
  rw [this, hx, mul_zero]
end GlobalTheory.LagIsotropic
