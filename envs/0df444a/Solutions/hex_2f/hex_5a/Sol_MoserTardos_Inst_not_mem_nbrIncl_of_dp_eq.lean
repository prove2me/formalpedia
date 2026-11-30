-- Prove2me | solution 1 for MoserTardos.Inst.not_mem_nbrIncl_of_dp_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:22:16.945088+00:00
-- url     : https://prove2.me/submissions/dd7890fb-fa6b-4bf8-993e-cd65bd43e3f9

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_2c.hex_6f.Thm_MoserTardos_Inst_le_of_mem
public import Theorems.hex_49.hex_f9.Thm_MoserTardos_Inst_dp_lt
public import Theorems.hex_48.hex_20.Thm_MoserTardos_Inst_adj_of_mem_nbrIncl
public import Theorems.hex_fe.hex_19.Thm_MoserTardos_Inst_mem_nbrIncl_comm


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
    (hu : I.Mem T s u) (hne : r ≠ u) (hd : I.dp T s r = I.dp T s u) :
    I.lab T j₀ r ∉ I.nbrIncl (I.lab T j₀ u) := by
  intro h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := (I.dp_lt hlt (I.le_of_mem hu) (I.adj_of_mem_nbrIncl hs hr hu h) hu).2
    omega
  · have := (I.dp_lt hlt (I.le_of_mem hr)
      (I.adj_of_mem_nbrIncl hs hu hr (I.mem_nbrIncl_comm h)) hr).2
    omega
end MoserTardos.Inst
