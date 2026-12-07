-- Prove2me | solution 2 for BookProof.ChapterLorentzTranslation.gamma_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:58:16.008795+00:00
-- url     : https://prove2.me/submissions/4fc90b63-598f-4330-a39e-495cefce024c

-- Generated from ChapterLorentzTranslation.lean — theorem BookProof.ChapterLorentzTranslation.gamma_nonneg
import Mathlib
import Definitions.hex_ce.hex_d5.Def_ChapterLorentzTranslation
open BookProof.ChapterLorentzTranslation



open scoped BigOperators
theorem solution (w : Fin 3 → ℝ) : 0 ≤ gamma w := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
