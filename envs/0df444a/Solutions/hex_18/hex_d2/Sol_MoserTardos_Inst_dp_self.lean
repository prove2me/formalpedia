-- Prove2me | solution 1 for MoserTardos.Inst.dp_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:15:59.060086+00:00
-- url     : https://prove2.me/submissions/b76c3a11-d934-49a6-952e-1f9129d3f7c6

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
theorem _root_.solution : I.dp T s s = 0 := by
  unfold dp
  rw [wd_self]
  rfl
end MoserTardos.Inst
