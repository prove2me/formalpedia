-- Prove2me | solution 1 for MoserTardos.Inst.le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:11.048719+00:00
-- url     : https://prove2.me/submissions/d8d6db31-93b0-4ae0-a14c-b04cfe2cfe5e

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_db.hex_53.Thm_MoserTardos_Inst_wd_of_ne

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
theorem _root_.solution {r : ℕ} (h : I.Mem T s r) : r ≤ s := by
  classical
  by_contra hrs
  apply h
  rw [I.wd_of_ne T s (by omega), Ioc_eq_empty (by omega), sup_empty]
end MoserTardos.Inst
