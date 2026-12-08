-- Prove2me | solution 2 for ULHC.perp_bf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:02:11.806337+00:00
-- url     : https://prove2.me/submissions/8b7a38a9-d5bf-448a-9c34-2bd1ea82bca0

import Definitions.hex_ff.hex_4b.Def_ULHC_Near
import Definitions.hex_b2.hex_ee.Def_ULHC_Touch
set_option autoImplicit true
open ULHC
open Finset
theorem solution {F : Finset Edge} {d : Pt} {s tf : Side} {P : Prop} (g1 : lat1 d tf ∈ F ↔ P)
    (g2 : lat2 d tf ∈ F ↔ P)
    (fl : (lat1 d tf = back d s ∧ lat2 d tf = front d s) ∨ (lat1 d tf = front d s ∧ lat2 d tf = back d s)) :
    back d s ∈ F ↔ front d s ∈ F := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold back; try unfold front; first | tauto | simp_all | grind | aesop)
