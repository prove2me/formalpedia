-- Prove2me | solution 1 for Montgomery.ind_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:37:40.804742+00:00
-- url     : https://prove2.me/submissions/8665a3cf-ab80-4be6-86ef-554c72f5205d

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {P : Prop} [Decidable P] (h : P) : ind P = 1 := if_pos h
end Montgomery
