-- Prove2me | solution 1 for BookProof.ChapterAbelianGelfandModel.exists_probabilityMeasure_of_state_of_positive_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:10:17.135047+00:00
-- url     : https://prove2.me/submissions/2ccd7c11-8b60-49bd-b7f7-6b7e3aa77fb4

-- Corrected statement of BookProof.ChapterAbelianGelfandModel.exists_probabilityMeasure_of_state.
-- The retired node's target silently dropped the hypothesis this statement needs
-- (see its description); here the hypothesis is an explicit binder of the theorem
-- below, so a re-export cannot lose it.  Source of record:
-- timepiece/BookProof/ChapterAbelianGelfandModel.lean (Lean 4.28) and timepiece331/BookProof/ChapterAbelianGelfandModel.lean (Lean 4.33.1).
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Mathlib
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Theorems.hex_66.hex_75.Thm_BookProof_ChapterAbelianGelfandModel_exists_probabilityMeasure_of_state_inc
open BookProof.ChapterAbelianGelfandModel


open MeasureTheory Complex WeakDual CompactlySupported CompactlySupportedContinuousMap
open scoped ComplexOrder


open BookProof.ChapterLinftyMultiplication

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
variable {X : Type*} [TopologicalSpace X]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  (psi : C(X, ℂ) →ₗ[ℂ] ℂ) (hpos : ∀ g : C(X, ℂ), 0 ≤ psi (star g * g))
theorem solution (hpos : ∀ g : C(X, ℂ), 0 ≤ psi (star g * g)) (hone : psi 1 = 1) : ∃ mu : Measure X, IsProbabilityMeasure mu ∧ ∀ g : C(X, ℂ), psi g = ∫ x, g x ∂mu := by
  exact BookProof.ChapterAbelianGelfandModel.exists_probabilityMeasure_of_state_inc (psi := psi) (hpos := hpos) hone
