-- Prove2me | solution 3 for BookProof.ChapterH1.phi_succ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:40.803804+00:00
-- url     : https://prove2.me/submissions/12a96875-59fb-42d5-b1e5-f67e28413417

-- Generated from ChapterH1.lean — theorem BookProof.ChapterH1.phi_succ_apply
import Mathlib
import Definitions.hex_18.hex_d7.Def_ChapterH1
open BookProof.ChapterH1






open scoped BigOperators
open intervalIntegral


noncomputable section
theorem solution (k : ℕ) (z : ℂ) :
    phi (k + 1) z = ∫ s in (0 : ℝ)..1, Complex.exp (s * z) * (1 - s) ^ k / k.factorial := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Complex.exp; try unfold k.factorial; first | rfl | simp_all | ring | omega | grind | aesop)
