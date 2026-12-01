-- Prove2me | solution 1 for ThreeFlow.kappa_congr_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:07:37.995905+00:00
-- url     : https://prove2.me/submissions/bd44b4d5-7b91-4365-ada8-a28763e924f1

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M : MG V E} {g h : E → ZMod 3} {v : V} {e : E} (hgh : g e = h e) :
    kappa M g v e = kappa M h v e := by
  simp [kappa, hgh]
end ThreeFlow
