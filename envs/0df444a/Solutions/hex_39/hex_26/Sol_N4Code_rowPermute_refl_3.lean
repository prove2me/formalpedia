-- Prove2me | solution 3 for N4Code.rowPermute_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:54.731999+00:00
-- url     : https://prove2.me/submissions/1ac990db-fcee-46bf-ac80-692da9326138

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
theorem solution (c : Column) : rowPermute (Equiv.refl (Fin 4)) c = c := by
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
  | (try unfold rowPermute; try unfold Equiv.refl; first | rfl | omega | ring | norm_num | simp_all | grind)
