-- Prove2me | solution 1 for Nikodym.card_compl_pow_mul_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:34:00.056523+00:00
-- url     : https://prove2.me/submissions/892fc949-6ea6-43f1-bf63-5796530c7c9b

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main
import Definitions.hex_f1.hex_5e.Def_Nikodym_Main
import Theorems.hex_14.hex_db.Thm_Nikodym_LowerBound_algebraInterface
import Theorems.hex_65.hex_96.Thm_Nikodym_LowerBound_card_compl_pow_mul_card_le_of_interface


set_option autoImplicit true
open Real
open Nikodym
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}
namespace Nikodym
theorem _root_.solution (hd : 2 ≤ d) (N : Finset (Fin d → F)) (hN : IsNikodym N) :
    (Fintype.card F ^ d - N.card) ^ 2 ^ (d - 1) * Fintype.card F ≤
      (8 * d ^ 2 + 1) ^ 2 ^ (d - 1) * Fintype.card F ^ (d * 2 ^ (d - 1)) :=
  LowerBound.card_compl_pow_mul_card_le_of_interface (LowerBound.algebraInterface F d) hd N hN
end Nikodym
