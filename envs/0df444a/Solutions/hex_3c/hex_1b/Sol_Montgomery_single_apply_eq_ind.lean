-- Prove2me | solution 1 for Montgomery.single_apply_eq_ind
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:33:35.254308+00:00
-- url     : https://prove2.me/submissions/0cebe279-cfd4-41bc-9bb4-910232f63a1f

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
theorem _root_.solution (T K : Finset V) :
    (Pi.single T (1 : ℝ) : Finset V → ℝ) K = ind (K = T) := by
  rw [Pi.single_apply]
  rfl
end Montgomery
