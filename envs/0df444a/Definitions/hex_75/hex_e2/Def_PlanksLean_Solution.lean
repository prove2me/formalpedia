-- Prove2me | Definitions.hex_75.hex_e2.Def_PlanksLean_Solution
-- name    : PlanksLean_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:12:01.415356+00:00
-- url     : https://prove2.me/theorems/75e29553-2ffc-5a5c-b5dc-498feaea8d01
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/Solution.lean

module
public import Mathlib
public import Definitions.hex_11.hex_2c.Def_PlanksLean_Overlap_Main
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators InnerProductSpace
abbrev Plane := EuclideanSpace ℝ (Fin 2)
end


