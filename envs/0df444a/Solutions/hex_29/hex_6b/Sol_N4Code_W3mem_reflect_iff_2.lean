-- Prove2me | solution 2 for N4Code.W3mem_reflect_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:59:18.166355+00:00
-- url     : https://prove2.me/submissions/56c4cfbb-5c13-4f9f-aa14-b82bd7cae6a2

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
theorem solution {n : ℕ} (C : Code n) (d w3 w6 : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6)) (h36 : count C 3 ≤ count C 6) :
    W3mem C d w3 w6 ↔
      W3primeMem C d (w6 - (count C 6 - count C 3) / 2) (w3 + (count C 6 - count C 3) / 2) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold W3mem; try unfold W3primeMem; try unfold count; first | tauto | simp_all | grind | aesop)
