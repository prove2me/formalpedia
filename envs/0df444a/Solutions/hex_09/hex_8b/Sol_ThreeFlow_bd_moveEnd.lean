-- Prove2me | solution 1 for ThreeFlow.bd_moveEnd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:19:56.504233+00:00
-- url     : https://prove2.me/submissions/c91df054-d267-4b93-b0f0-b6260b44fd29

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Theorems.hex_68.hex_de.Thm_ThreeFlow_agreeOff_moveEnd
public import Theorems.hex_96.hex_fa.Thm_ThreeFlow_bd_modify


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (e : E) (u w : V) (g : E → ZMod 3) (v : V) :
    (moveEnd M e u w).bd g v + kappa M g v e = M.bd g v + kappa (moveEnd M e u w) g v e := by
  have h := bd_modify (agreeOff_moveEnd M e u w) g v
  rwa [sum_singleton, sum_singleton] at h
end ThreeFlow
