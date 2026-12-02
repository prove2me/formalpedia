-- Prove2me | solution 1 for BookProof.ChapterAbelianCyclicModel.cyclic_representation_multiplication_model_of_cyclic_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:56.387379+00:00
-- url     : https://prove2.me/submissions/40f285fb-882a-4b4b-b5df-67ecc312b235

-- Corrected statement of BookProof.ChapterAbelianCyclicModel.cyclic_representation_multiplication_model.
-- The retired node's target silently dropped the hypothesis this statement needs
-- (see its description); here the hypothesis is an explicit binder of the theorem
-- below, so a re-export cannot lose it.  Source of record:
-- timepiece/BookProof/ChapterAbelianCyclicModel.lean (Lean 4.28) and timepiece331/BookProof/ChapterAbelianCyclicModel.lean (Lean 4.33.1).
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Mathlib
import Definitions.hex_87.hex_f3.Def_ChapterAbelianCyclicModel
import Theorems.hex_d6.hex_b1.Thm_BookProof_ChapterAbelianCyclicModel_cyclic_representation_multiplication_model_inc
open BookProof.ChapterAbelianCyclicModel


open MeasureTheory Complex WeakDual
open scoped ComplexOrder


open BookProof.ChapterAbelianGelfandModel


variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (pi : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (xi : H)

variable (hcyc : DenseRange (repVec pi xi))
theorem solution (hcyc : DenseRange (repVec pi xi)) (hxi : ‖xi‖ = 1) : ∃ (mu : Measure X) (_ : IsProbabilityMeasure mu) (U : Lp ℂ 2 mu ≃ₗᵢ[ℂ] H), (∀ (g : C(X, ℂ)) (u : Lp ℂ 2 mu), U (mulRep mu g u) = pi g (U u)) ∧ (∀ (g : C(X, ℂ)) (v : H), U.symm (pi g v) = mulRep mu g (U.symm v)) := by
  exact BookProof.ChapterAbelianCyclicModel.cyclic_representation_multiplication_model_inc (pi := pi) (xi := xi) (hcyc := hcyc) hxi
