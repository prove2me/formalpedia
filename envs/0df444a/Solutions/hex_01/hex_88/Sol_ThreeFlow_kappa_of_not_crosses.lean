-- Prove2me | solution 1 for ThreeFlow.kappa_of_not_crosses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:09:43.781262+00:00
-- url     : https://prove2.me/submissions/7771b07f-3456-4732-b046-4afb54530e41

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_c4.hex_42.Thm_ThreeFlow_sum_kappa_of_not_crosses

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M : MG V E} {v : V} {e : E} (h : ¬ Crosses M {v} e)
    (g : E → ZMod 3) : kappa M g v e = 0 := by
  have := sum_kappa_of_not_crosses h g
  rwa [sum_singleton] at this
end ThreeFlow
