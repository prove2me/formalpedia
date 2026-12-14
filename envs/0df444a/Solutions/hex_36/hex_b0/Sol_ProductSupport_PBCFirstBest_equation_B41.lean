-- Prove2me | solution 1 for ProductSupport.PBCFirstBest.equation_B41
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:55.108157+00:00
-- url     : https://prove2.me/submissions/a24eab87-b09d-4a69-ab78-3dcba1c0aa11

import Mathlib
import Definitions.hex_4b.hex_c5.Def_ProductSupport_PBCFirstBest_Model

open ProductSupport.PBCFirstBest

private lemma slack_iff {a b d : ℝ} (h : a - b = d) :
    a - b = d ∧ (b ≤ a ↔ 0 ≤ d) :=
  ⟨h, by rw [← h, sub_nonneg]⟩

theorem solution (P : Params) (hS : P.Standing) (muL muH : ℝ)
    (hmuL : 0 < muL) (hmuH : 0 < muH)
    (hneL : muL ≠ P.lamL) (hneH : muH ≠ P.lamH) :
    (custPayoff P P.lamL ⟨vBinding P P.lamL P.ML muL, muL⟩ -
      custPayoff P P.lamL ⟨vBinding P P.lamH P.MH muH, muH⟩ =
      P.ML + P.MH * (-P.lamL + muH) / (P.lamH - muH)) ∧
    (custPayoff P P.lamL ⟨vBinding P P.lamH P.MH muH, muH⟩ ≤
      custPayoff P P.lamL ⟨vBinding P P.lamL P.ML muL, muL⟩ ↔ 0 ≤ P.ML + P.MH * (-P.lamL + muH) / (P.lamH - muH)) := by
  apply slack_iff
  dsimp only [custPayoff, uptime, vBinding]
  field_simp [hmuL.ne', hmuH.ne', sub_ne_zero.mpr hneL.symm, sub_ne_zero.mpr hneH.symm]
  ring
