-- Prove2me | solution 3 for AaronsonAmbainis.Bridge.hasDegreeLE_iff_hasDegLE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:29:42.039891+00:00
-- url     : https://prove2.me/submissions/3f56757a-9d41-4ada-82af-1057f3a16244

import Definitions.hex_45.hex_d7.Def_AaronsonAmbainis_Bridge_Basic
import Definitions.hex_00.hex_ba.Def_AaronsonAmbainis_Bridge_ZeroOne
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
theorem solution {f : Cube ι → ℝ} {d : ℕ} :
    HasDegreeLE f d ↔ HasDegLE (fun b => if b then (-1 : ℝ) else 1) f d := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
