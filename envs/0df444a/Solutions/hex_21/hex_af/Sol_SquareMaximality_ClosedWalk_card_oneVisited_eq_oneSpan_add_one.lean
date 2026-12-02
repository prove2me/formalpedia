-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.card_oneVisited_eq_oneSpan_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:36:24.068602+00:00
-- url     : https://prove2.me/submissions/baf4cff5-6c24-40ac-b4a8-8a082f126e46

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Theorems.hex_4a.hex_6c.Thm_SquareMaximality_ClosedWalk_oneVisited_eq_Icc
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


section
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
private theorem min_oneVisited_nonpos {n : ℕ} (γ : OneWord n) :
    (oneVisited γ).min' (oneVisited_nonempty γ) ≤ 0 :=
  Finset.min'_le _ 0 (zero_mem_oneVisited γ)
private theorem max_oneVisited_nonneg {n : ℕ} (γ : OneWord n) :
    0 ≤ (oneVisited γ).max' (oneVisited_nonempty γ) :=
  Finset.le_max' _ 0 (zero_mem_oneVisited γ)
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (γ : OneWord n) :
    (oneVisited γ).card = oneSpan γ + 1 := by
  rw [oneVisited_eq_Icc, Int.card_Icc]
  simp only [oneSpan]
  have hle : (oneVisited γ).min' (oneVisited_nonempty γ) ≤
      (oneVisited γ).max' (oneVisited_nonempty γ) :=
    (min_oneVisited_nonpos γ).trans (max_oneVisited_nonneg γ)
  omega
end SquareMaximality.ClosedWalk
