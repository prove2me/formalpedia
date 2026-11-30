-- Prove2me | solution 1 for DCPenalty.Penalty.corollary_2_1
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-10-31T15:48:49.428268+00:00
-- url     : https://prove2.me/submissions/f8b340d0-2847-49ea-86f8-bae337801fa2

import Mathlib
import Definitions.hex_cc.hex_4b.Def_ClarkeGradients_MaxFunctions_HasOneSidedDirDeriv
import Definitions.hex_eb.hex_d4.Def_DCPenalty_Penalty_Problem
import Definitions.hex_58.hex_ed.Def_DCPenalty_Penalty_Stationarity
import Definitions.hex_c4.hex_02.Def_DCPenalty_Penalty_Algorithm
import Theorems.hex_ea.hex_0a.Thm_DCPenalty_Penalty_eq_2_1
import Theorems.hex_b4.hex_4d.Thm_DCPenalty_Penalty_proposition_2_1

open Filter Topology ClarkeGradients.MaxFunctions DCPenalty.Penalty

theorem solution {n m : ℕ} (P : DCProblem n m) (hP : P.Standing)
    {xbar : EuclideanSpace ℝ (Fin n)} (hfeas : xbar ∈ P.Ω) (hact : (P.Ieq xbar).Nonempty)
    (hpscq : P.PSCQ xbar) :
    tangentConeB P.Ω xbar = ⋃ jj ∈ P.Jtup xbar, P.C jj xbar ∧
      ⋃ jj ∈ P.Jtup xbar, P.C jj xbar = ⋃ jj ∈ P.Jtup xbar, tangentConeB (P.Y jj xbar) xbar := by
  have hp := fun jj (hjj : jj ∈ P.Jtup xbar) =>
    proposition_2_1 P hP hfeas hact hjj (hpscq jj hjj)
  constructor
  · rw [eq_2_1 P hP xbar hfeas]
    refine Set.iUnion₂_congr (fun jj hjj => (hp jj hjj).2)
  · refine Set.iUnion₂_congr (fun jj hjj => ?_)
    rw [(hp jj hjj).1, (hp jj hjj).2]
