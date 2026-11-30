-- Prove2me | solution 1 for MoserTardos.Inst.ev_of_logAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:18:20.971999+00:00
-- url     : https://prove2.me/submissions/b6bc9e43-0b24-42a3-843c-0f2d07fa986f

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_37.hex_54.Thm_MoserTardos_Inst_ev_of_firstViolated

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution {T : ι → ℕ → α} {r : ℕ} {j : Fin n} (h : I.logAt T r = some j) :
    I.ev j (I.run T r).val :=
  I.ev_of_firstViolated h
end MoserTardos.Inst
