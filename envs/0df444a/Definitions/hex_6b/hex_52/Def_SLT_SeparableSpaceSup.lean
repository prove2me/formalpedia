-- Prove2me | Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
-- name    : SLT_SeparableSpaceSup
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:49:02.783652+00:00
-- url     : https://prove2.me/theorems/6b5285ed-250a-55c4-94ea-b74d8aafa8e4
-- title:
--   Separable Space Sup
-- statement:
--   Definitions and structural lemmas for Separable Space Sup, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean

import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
set_option autoImplicit false
universe u v
open TopologicalSpace


