-- Prove2me | solution 1 for BookProof.FriedrichsExtension.friedrichs_hypothesis_holds_of_complete_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:35.210688+00:00
-- url     : https://prove2.me/submissions/2d8bd026-2cce-4b33-ae0b-e6cbcbb913c7

-- Corrected statement of BookProof.FriedrichsExtension.friedrichs_hypothesis_holds.
-- The retired node's target silently dropped the hypothesis this statement needs
-- (see its description); here the hypothesis is an explicit binder of the theorem
-- below, so a re-export cannot lose it.  Source of record:
-- timepiece/BookProof/Toolbox/ChapterFriedrichsExtension.lean (Lean 4.28) and timepiece331/BookProof/ChapterFriedrichsExtension/Part2.lean (Lean 4.33.1).
import Mathlib
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Theorems.hex_21.hex_3d.Thm_BookProof_FriedrichsExtension_friedrichs_extension_exists_complete
open BookProof.FriedrichsExtension



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem solution [CompleteSpace F] : ∀ (D' : Submodule ℂ F) (H' : D' →ₗ[ℂ] F), Dense (D' : Set F) → SymmetricOn D' H' → (∀ x : D', 0 ≤ quadForm H' x) → ∃ (Dom : Submodule ℂ F) (A : Dom →ₗ[ℂ] F), IsPositiveSelfAdjointExtension H' A := by
  intro D' H' hdense hsym hpos
  exact BookProof.FriedrichsExtension.friedrichs_extension_exists_complete
    { dom := D', op := H', sym := hsym, pos := hpos } hdense
