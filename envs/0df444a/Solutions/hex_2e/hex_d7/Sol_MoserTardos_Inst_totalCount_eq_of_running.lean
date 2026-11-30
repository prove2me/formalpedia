-- Prove2me | solution 1 for MoserTardos.Inst.totalCount_eq_of_running
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:53:40.033555+00:00
-- url     : https://prove2.me/submissions/3f594b20-ffff-4a90-af4a-41c920fa84e7

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}
namespace MoserTardos.Inst
theorem _root_.solution {T : ι → ℕ → α} {t : ℕ} (h : ∀ s < t, (I.logAt T s).isSome) :
    I.totalCount T t = t := by
  classical
  unfold totalCount
  rw [filter_true_of_mem fun s hs => h s (mem_range.1 hs), card_range]
end MoserTardos.Inst
