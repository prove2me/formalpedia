-- Prove2me | solution 1 for MoserTardos.Inst.logAt_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:47:00.935761+00:00
-- url     : https://prove2.me/submissions/0bd4fbf3-65b7-4f51-9311-28bbc072ec7f

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_47.hex_89.Thm_MoserTardos_Inst_exists_up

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
theorem _root_.solution (hs : I.logAt T s = some j₀) {r : ℕ} (hr : I.Mem T s r) :
    I.logAt T r = some (I.lab T j₀ r) := by
  by_cases hrs : r = s
  · subst hrs
    simp [lab, hs]
  · obtain ⟨u, -, -, ⟨x, y, hx, -, -⟩, -⟩ := I.exists_up hr hrs
    simp [lab, hx]
end MoserTardos.Inst
