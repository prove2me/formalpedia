-- Prove2me | solution 1 for MoserTardos.Inst.mem_descF_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:56:29.937077+00:00
-- url     : https://prove2.me/submissions/b209bf41-a774-4846-9855-5c68e52ddd62

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_38.hex_26.Thm_MoserTardos_Inst_mem_self
public import Theorems.hex_03.hex_e1.Thm_MoserTardos_Inst_mem_of_isDesc
public import Theorems.hex_13.hex_c2.Thm_MoserTardos_Inst_isDesc_of_mem
public import Theorems.hex_53.hex_8b.Thm_MoserTardos_Inst_mem_descF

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
theorem _root_.solution {u : ℕ} : u ∈ I.descF T s s ↔ I.Mem T s u :=
  I.mem_descF.trans ⟨fun h => I.mem_of_isDesc h I.mem_self, I.isDesc_of_mem⟩
end MoserTardos.Inst
