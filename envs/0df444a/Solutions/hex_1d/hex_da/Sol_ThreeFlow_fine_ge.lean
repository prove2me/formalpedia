-- Prove2me | solution 1 for ThreeFlow.fine_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:43:44.22569+00:00
-- url     : https://prove2.me/submissions/5fd2eed8-e36d-494d-9c5e-7077d5e8d278

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : Fine d b) : 5 ≤ d := by
  unfold Fine Roomy at h
  omega
end ThreeFlow
