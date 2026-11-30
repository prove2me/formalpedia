-- Prove2me | solution 1 for BookProof.ChapterMackeyImprimitivity.mackeyMap_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:31:56.108572+00:00
-- url     : https://prove2.me/submissions/cdd66593-0500-4512-a44c-b64045e0bbcd

-- Generated from ChapterMackeyImprimitivity.lean — solution of BookProof.ChapterMackeyImprimitivity.mackeyMap_norm_sq
import Mathlib
import Definitions.hex_95.hex_b0.Def_ChapterMackeyImprimitivity
import Theorems.hex_b8.hex_03.Thm_BookProof_ChapterMackeyImprimitivity_ImprimitivitySystem_pvm_parseval
import Theorems.hex_03.hex_9c.Thm_BookProof_ChapterMackeyImprimitivity_mackeyMap_norm
open BookProof.ChapterMackeyImprimitivity



open scoped InnerProductSpace
open Finset


variable {G : Type*} [Group G] {X : Type*} [Fintype X] [MulAction G X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {G : Type*} [Group G] {X : Type*} [Fintype X] [MulAction G X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (S : ImprimitivitySystem G X E)
variable (S : ImprimitivitySystem G X E) (x₀ : X) (s : X → G)
variable {S x₀ s}

set_option maxHeartbeats 1000000 in
theorem solution (ψ : E) : ∑ x : X, ‖mackeyMap S s ψ x‖ ^ 2 = ‖ψ‖ ^ 2 := by

  simp only [mackeyMap_norm]
  exact S.pvm_parseval ψ
