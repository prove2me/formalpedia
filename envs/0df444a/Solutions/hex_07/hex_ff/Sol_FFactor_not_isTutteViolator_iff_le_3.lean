-- Prove2me | solution 3 for FFactor.not_isTutteViolator_iff_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:42.522955+00:00
-- url     : https://prove2.me/submissions/eb161702-74e6-4746-9da0-9931538279ad

module
public import Mathlib
public import Definitions.hex_d1.hex_46.Def_FFactorLib_FFactorDefs
public import Definitions.hex_8a.hex_07.Def_FFactorLib_FFactorSuff
public import Definitions.hex_54.hex_6c.Def_FFactorLib_FFactorCount
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph Classical
open FFactor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {f : V → ℕ}
  {U : Set (GV G f)}
omit [DecidableEq V]
theorem solution {U' : Set (GV G f)} :
    (gadget G f).IsTutteViolator U' ↔ U'.ncard < (del (gadget G f) U').oddComponents.ncard := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold gadget; try unfold IsTutteViolator; try unfold U'.ncard; first | tauto | simp_all | grind | aesop)
