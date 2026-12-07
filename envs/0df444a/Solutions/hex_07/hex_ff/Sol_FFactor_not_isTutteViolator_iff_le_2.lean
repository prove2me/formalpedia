-- Prove2me | solution 2 for FFactor.not_isTutteViolator_iff_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:54.626101+00:00
-- url     : https://prove2.me/submissions/6fe906e3-5544-44a1-95eb-250c57dd4253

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
