-- Prove2me | Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
-- name    : Besicovitch_Geometry_BallUnion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:11:50.552457+00:00
-- url     : https://prove2.me/theorems/360dc0e2-338d-547b-bc3c-1939d4641581
-- title:
--   Ball Union
-- statement:
--   Definitions and structural lemmas for Ball Union, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Set
namespace Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]
def finiteBallUnion (support : Finset ι) (center : support → X) (radius : support → ℝ) :
    Set X :=
  ⋃ i : support, Metric.ball (center i) (radius i)
end Besicovitch


