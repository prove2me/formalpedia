-- Prove2me | solution 1 for Montgomery.termB_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:36:38.888579+00:00
-- url     : https://prove2.me/submissions/362c3b5e-d341-437f-a6e5-7d22e96da6a4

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
namespace Montgomery
theorem _root_.solution (u : V) (p : V × V × ℝ) :
    termB u p = p.2.2 * (ind (u = p.1) - ind (u = p.2.1)) := rfl
end Montgomery
