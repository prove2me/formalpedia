-- Prove2me | solution 1 for BrooksColouring.brooks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:10:37.375819+00:00
-- url     : https://prove2.me/submissions/45b15451-ec8a-495d-9bfc-7c82e0853e96

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_98.hex_d2.Thm_BrooksTheorem_brooks


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BrooksColouring
variable {V : Type*}
namespace BrooksColouring
theorem _root_.solution [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hK : G ≠ ⊤) (hC : ∀ n, Odd n → IsEmpty (G ≃g cycleGraph n)) :
    G.Colorable G.maxDegree :=
  BrooksTheorem.brooks G hconn hK hC
end BrooksColouring
