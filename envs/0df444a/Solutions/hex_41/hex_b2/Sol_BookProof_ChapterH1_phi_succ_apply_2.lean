-- Prove2me | solution 2 for BookProof.ChapterH1.phi_succ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:47:16.808056+00:00
-- url     : https://prove2.me/submissions/90887dfd-b842-4d02-a09f-32c93bef7b65

-- Generated from ChapterH1.lean — theorem BookProof.ChapterH1.phi_succ_apply
import Mathlib
import Definitions.hex_18.hex_d7.Def_ChapterH1
open BookProof.ChapterH1






open scoped BigOperators
open intervalIntegral


noncomputable section
theorem solution (k : ℕ) (z : ℂ) :
    phi (k + 1) z = ∫ s in (0 : ℝ)..1, Complex.exp (s * z) * (1 - s) ^ k / k.factorial := by 
  rfl
