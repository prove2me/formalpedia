-- Prove2me | solution 3 for N4Code.rowPermute_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:27.874336+00:00
-- url     : https://prove2.me/submissions/d49abc7a-c343-4b15-bad2-ad3facb83c17

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
theorem solution (ρ₁ ρ₂ : Equiv (Fin 4) (Fin 4)) (c : Column) :
    rowPermute ρ₁ (rowPermute ρ₂ c) = rowPermute (ρ₁.trans ρ₂) c := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rowPermute; try unfold trans; first | rfl | omega | ring | norm_num | simp_all | grind)
