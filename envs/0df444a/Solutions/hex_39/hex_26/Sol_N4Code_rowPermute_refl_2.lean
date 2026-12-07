-- Prove2me | solution 2 for N4Code.rowPermute_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:58.975786+00:00
-- url     : https://prove2.me/submissions/bed28274-dc6d-470f-8edb-976e87874a64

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
