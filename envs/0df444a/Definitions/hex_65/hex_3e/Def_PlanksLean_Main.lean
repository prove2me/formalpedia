-- Prove2me | Definitions.hex_65.hex_3e.Def_PlanksLean_Main
-- name    : PlanksLean_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:01:27.077209+00:00
-- url     : https://prove2.me/theorems/653eb200-1460-5bb1-90f7-64959c5093ba
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Main.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 128
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option pp.fullNames true
set_option pp.structureInstances true
set_option pp.coercions.types true
set_option pp.funBinderTypes true
set_option pp.letVarTypes true
set_option pp.piBinderTypes true
set_option grind.warning false


