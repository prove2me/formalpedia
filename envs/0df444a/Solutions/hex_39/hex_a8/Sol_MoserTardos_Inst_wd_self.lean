-- Prove2me | solution 1 for MoserTardos.Inst.wd_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:12.94107+00:00
-- url     : https://prove2.me/submissions/b3811588-f2db-423c-bce9-5a333728fec7

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
namespace MoserTardos.Inst
theorem _root_.solution : I.wd T s s = 0 := by
  rw [wd, if_pos rfl]
end MoserTardos.Inst
