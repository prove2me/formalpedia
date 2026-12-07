-- Prove2me | solution 2 for QuadraticFloor.weight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:11:11.517757+00:00
-- url     : https://prove2.me/submissions/60137550-ccbc-42fa-b957-a50dff59bb93

module
public import Definitions.hex_64.hex_94.Def_QuadraticFloor_Corollaries
public import Definitions.hex_40.hex_1d.Def_QuadraticFloor_CoefficientFive
set_option autoImplicit true
@[expose] public section
public section
open QuadraticFloor
open Finset
theorem solution (ψ : DirichletCharacter ℂ 5) (B : ℤ) :
    (starRingEnd ℂ (ψ (B : ZMod 5))) ^ 2 = starRingEnd ℂ (ψ ((B : ZMod 5) ^ 2)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
