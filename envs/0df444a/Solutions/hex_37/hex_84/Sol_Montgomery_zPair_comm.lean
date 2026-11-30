-- Prove2me | solution 1 for Montgomery.zPair_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:12:58.166231+00:00
-- url     : https://prove2.me/submissions/2ec6b7a1-e7d4-41a9-a207-a89d24d96ffa

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (x y : V) : zPair r G x y = zPair r G y x := by
  unfold zPair
  congr 1
  ext K
  simp only [mem_filter]
  tauto
end Montgomery
