-- Prove2me | solution 1 for Montgomery.eBetween_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:55:20.530323+00:00
-- url     : https://prove2.me/submissions/8e8b6ef0-c5c5-4a33-af85-5d8305372530

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Theorems.hex_68.hex_6e.Thm_Montgomery_eBetween_eq

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (i j : Fin r) : eBetween G part i j = eBetween G part j i := by
  rw [eBetween_eq, eBetween_eq, sum_comm]
  simp only [G.adj_comm]
end Montgomery
