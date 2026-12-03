-- Prove2me | solution 1 for Gp91.GlobalTheory.TensOrth.hh_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:16.934217+00:00
-- url     : https://prove2.me/submissions/ff88793c-b595-44b9-a109-7aabbf63a3b1

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt

open BranchingSupport
open scoped InnerProductSpace BigOperators
set_option autoImplicit false

theorem solution {k r : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ]
    (Γ : Matrix ι ι ℂ) (R : Rep k r) (x : ι → R.H) (y : κ → ι → R.H) :
    hh Γ R x (fun c => ∑ J, y J c) = ∑ J, hh Γ R x (y J) := by
  classical
  simp only [hh, sum_inner, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ J, ∑ j, Γ i j * ⟪y J i, x j⟫_ℂ := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm
