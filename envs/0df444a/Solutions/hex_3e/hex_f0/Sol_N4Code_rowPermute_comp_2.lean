-- Prove2me | solution 2 for N4Code.rowPermute_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:30.657559+00:00
-- url     : https://prove2.me/submissions/d7151ad8-07b8-45ae-b8cc-b72d13775ef6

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
