-- Prove2me | Definitions.hex_c9.hex_cf.Def_Besicovitch_Rectifiability_Decomposition
-- name    : Besicovitch_Rectifiability_Decomposition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:09:55.921673+00:00
-- url     : https://prove2.me/theorems/c9cf1887-846a-5260-86c9-cf871cab8f33
-- title:
--   Decomposition
-- statement:
--   Definitions and structural lemmas for Decomposition, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Decomposition.lean

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Order.IsLUB
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology
namespace Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
end Besicovitch


