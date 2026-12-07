-- Prove2me | solution 2 for BookProof.ChapterIrreversible.bornDist_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:00:03.187498+00:00
-- url     : https://prove2.me/submissions/afdbf379-a55d-4770-a7f6-2877c0dd74af

-- Generated from ChapterIrreversible.lean — theorem BookProof.ChapterIrreversible.bornDist_nonneg
import Mathlib
import Definitions.hex_15.hex_3c.Def_ChapterIrreversible
open BookProof.ChapterIrreversible


open scoped BigOperators
open Finset


variable {n : ℕ}
theorem solution (v : Fin n → ℂ) (a : Fin n) : 0 ≤ bornDist v a := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
