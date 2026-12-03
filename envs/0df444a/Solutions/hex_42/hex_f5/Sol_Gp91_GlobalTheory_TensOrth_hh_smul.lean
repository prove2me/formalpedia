-- Prove2me | solution 1 for Gp91.GlobalTheory.TensOrth.hh_smul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:02.822404+00:00
-- url     : https://prove2.me/submissions/96e8cc84-bf4b-43f6-9a52-8e776360ad7d

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt

open BranchingSupport
open scoped InnerProductSpace
set_option autoImplicit false

theorem solution {k r : ℕ} {ι : Type} [Fintype ι]
    (Γ : Matrix ι ι ℂ) (R : Rep k r) (a b : ℂ) (x y : ι → R.H) :
    hh Γ R (fun c => a • x c) (fun c => b • y c) = a * star b * hh Γ R x y := by
  classical
  simp only [hh, inner_smul_left, inner_smul_right, starRingEnd_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
