-- Prove2me | solution 3 for BookProof.NsPartialFourier.partialFourier_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:39:59.947652+00:00
-- url     : https://prove2.me/submissions/92cd38b0-842b-4a09-a14d-c70fe150d83c

-- Generated from ChapterNsPartialFourier.lean — theorem BookProof.NsPartialFourier.partialFourier_norm
import Mathlib
import Definitions.hex_85.hex_d2.Def_ChapterNsPartialFourier
open BookProof.NsPartialFourier



open MeasureTheory SchwartzMap FourierTransform LineDeriv

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (V F) in
theorem solution (v : Lp F 2 (volume : Measure V)) :
    ‖partialFourier V F v‖ = ‖v‖ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold partialFourier; first | rfl | ring | abel | norm_num | simp_all | grind)
