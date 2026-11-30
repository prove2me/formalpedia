-- Prove2me | solution 1 for MoserTardos.Inst.eq_of_lab_dp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:53:39.507567+00:00
-- url     : https://prove2.me/submissions/af7b6e71-45c5-425c-8a84-779022ada4e0

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_2f.hex_5a.Thm_MoserTardos_Inst_not_mem_nbrIncl_of_dp_eq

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
theorem _root_.solution (hs : I.logAt T s = some j₀) {r u : ℕ} (hr : I.Mem T s r)
    (hu : I.Mem T s u) (hl : I.lab T j₀ r = I.lab T j₀ u) (hd : I.dp T s r = I.dp T s u) :
    r = u := by
  by_contra hne
  exact I.not_mem_nbrIncl_of_dp_eq hs hr hu hne hd (hl ▸ mem_insert_self _ _)
end MoserTardos.Inst
