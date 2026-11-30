-- Prove2me | Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
-- name    : LeanNct_Auto_Tao
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:24:42.059697+00:00
-- url     : https://prove2.me/theorems/cc4e13f7-abc0-5a31-9e93-888fa397ae61
-- title:
--   Tao
-- statement:
--   Definitions and structural lemmas for Tao, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Tao.lean

module
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
namespace Auto
open Filter MeasureTheory
open scoped Topology ENNReal BigOperators
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
end Auto


