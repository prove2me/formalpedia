-- Prove2me | solution 1 for MoserTardos.Inst.mem_of_isDesc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:16.169055+00:00
-- url     : https://prove2.me/submissions/d48a2052-b8b4-464f-ae47-c3cb736cd9c5

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_d0.hex_23.Thm_MoserTardos_Inst_par_spec

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
variable {j₀ : Fin n}
namespace MoserTardos.Inst
theorem _root_.solution {u r : ℕ} (h : I.IsDesc T s u r) (hr : I.Mem T s r) : I.Mem T s u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hr
  | head hab _ _ => exact (I.par_spec hab).2.2.2.2.1
end MoserTardos.Inst
