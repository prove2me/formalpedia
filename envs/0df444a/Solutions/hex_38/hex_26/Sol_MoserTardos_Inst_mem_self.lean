-- Prove2me | solution 1 for MoserTardos.Inst.mem_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:42:26.286644+00:00
-- url     : https://prove2.me/submissions/e06a4a63-b269-41ff-af8b-4969c1e7a1dd

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_39.hex_a8.Thm_MoserTardos_Inst_wd_self

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
namespace MoserTardos.Inst
theorem _root_.solution : I.Mem T s s := by
  unfold Mem
  rw [wd_self]
  exact WithBot.coe_ne_bot
end MoserTardos.Inst
