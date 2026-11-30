-- Prove2me | solution 1 for exists_mobiusFun_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:40:42.275777+00:00
-- url     : https://prove2.me/submissions/df6aabcd-1653-4450-8ae2-4dc188101790

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks

set_option autoImplicit true
open Set
noncomputable section
theorem _root_.solution {r ε : NNReal} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ c : NNReal, 0 < c ∧ mobiusFun c r < ε := by
  have h1r : 0 < 1 - r := tsub_pos_of_lt hr1
  have hden : 0 < ε * (1 - r) := mul_pos hε h1r
  refine ⟨r / (ε * (1 - r)), div_pos hr0 hden, ?_⟩
  rw [mobiusFun, div_lt_iff₀ (lt_of_lt_of_le hr0 le_self_add)]
  have hkey : r / (ε * (1 - r)) * (1 - r) = r / ε := by
    rw [div_mul_eq_mul_div, mul_comm ε (1 - r), ← div_div,
      mul_div_cancel_right₀ _ h1r.ne']
  rw [mul_add, hkey, ← mul_div_assoc, mul_div_cancel_left₀ _ hε.ne']
  exact lt_add_of_pos_left r (mul_pos hε hr0)
