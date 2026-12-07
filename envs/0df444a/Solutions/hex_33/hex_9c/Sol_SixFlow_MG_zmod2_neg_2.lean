-- Prove2me | solution 2 for SixFlow.MG.zmod2_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:03:02.97549+00:00
-- url     : https://prove2.me/submissions/05146e0a-3bb4-4b94-8a8f-0e257a48cfe9

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
theorem solution (x : ZMod 2) : -x = x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
