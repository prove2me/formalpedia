-- Prove2me | solution 1 for QuarterSumLadder.even_quartic_setting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:17:41.556445+00:00
-- url     : https://prove2.me/submissions/b099bd32-7ee4-41da-be44-ba3dca4a725a

module
public import Definitions.hex_c5.hex_c6.Def_QuarterSumLadder
public import Definitions.hex_53.hex_13.Def_QuarterSumLadder_Solution
public import Theorems.hex_d7.hex_26.Thm_QuarterSumLadder_char_even
public import Theorems.hex_40.hex_a8.Thm_QuarterSumLadder_char_two
public import Theorems.hex_f6.hex_c9.Thm_QuarterSumLadder_mod_eight_criterion


set_option autoImplicit true
@[expose] public section
public section
open QuarterSumLadder
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
namespace QuarterSumLadder
theorem _root_.solution {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1) (hχ : orderOf χ = 4) :
    χ (-1) = 1 ∧ (χ 2 = 1 ∨ χ 2 = -1) ∧ (χ 2 = 1 ↔ ∃ y : ZMod p, y ^ 4 = 2) :=
  ⟨char_even hp8 hχ, char_two hp8 hχ, (mod_eight_criterion hp8 hχ).2⟩
end QuarterSumLadder
