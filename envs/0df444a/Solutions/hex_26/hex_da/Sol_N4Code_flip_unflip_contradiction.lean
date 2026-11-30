-- Prove2me | solution 1 for N4Code.flip_unflip_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:23.421814+00:00
-- url     : https://prove2.me/submissions/effcb097-30ab-474b-b4c3-ff3dcfe91a05

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_80.hex_0a.Thm_N4Code_row0_false_of_colVal_356

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {ρ : Equiv (Fin 4) (Fin 4)} {c : Column}
    (h1 : colVal (rowPermute ρ c) = 3 ∨ colVal (rowPermute ρ c) = 5 ∨
      colVal (rowPermute ρ c) = 6)
    (h2 : colVal (rowPermute ρ (flipCol c)) = 3 ∨ colVal (rowPermute ρ (flipCol c)) = 5 ∨
      colVal (rowPermute ρ (flipCol c)) = 6) : False := by
  have hb1 : (rowPermute ρ c) 0 = false := row0_false_of_colVal_356 h1
  have hb2 : (rowPermute ρ (flipCol c)) 0 = false := row0_false_of_colVal_356 h2
  have hc1 : c (ρ 0) = false := by simpa [rowPermute] using hb1
  have hc2 : c (ρ 0) = true := by
    have hnot : !(c (ρ 0)) = false := by simpa [rowPermute, flipCol] using hb2
    cases h : c (ρ 0) <;> simp [h] at hnot ⊢
  by_cases hc : c (ρ 0) = true
  · rw [hc] at hc1
    simp at hc1
  · have hcf : c (ρ 0) = false := by
      cases h : c (ρ 0) <;> simp [h] at hc ⊢
    rw [hcf] at hc2
    simp at hc2
end N4Code
