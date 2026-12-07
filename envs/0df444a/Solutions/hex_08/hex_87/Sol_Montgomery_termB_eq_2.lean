-- Prove2me | solution 2 for Montgomery.termB_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:42:43.435891+00:00
-- url     : https://prove2.me/submissions/30e01148-9b81-4991-a19d-96735e7c15d7

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
theorem solution (u : V) (p : V × V × ℝ) :
    termB u p = p.2.2 * (ind (u = p.1) - ind (u = p.2.1)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
