-- Prove2me | solution 1 for SquareMaximality.nat_lt_of_log_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:32.142882+00:00
-- url     : https://prove2.me/submissions/73e4a27c-c9a6-41d2-a5f0-528e57af7eea

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hlog : Real.log (m : ℝ) < Real.log (n : ℝ)) :
    m < n := by
  have hmℝ : (0 : ℝ) < m := by exact_mod_cast hm
  have hnℝ : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : Real.exp (Real.log (m : ℝ)) < Real.exp (Real.log (n : ℝ)) :=
    Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hmℝ, Real.exp_log hnℝ] at hexp
  exact_mod_cast hexp
end SquareMaximality
