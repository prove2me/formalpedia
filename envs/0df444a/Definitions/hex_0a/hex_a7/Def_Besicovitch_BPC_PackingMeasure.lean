-- Prove2me | Definitions.hex_0a.hex_a7.Def_Besicovitch_BPC_PackingMeasure
-- name    : Besicovitch_BPC_PackingMeasure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:51:05.956262+00:00
-- url     : https://prove2.me/theorems/0aa70640-d741-5af3-beca-08c4a80527f3
-- title:
--   Packing Measure
-- statement:
--   Definitions and structural lemmas for Packing Measure, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/PackingMeasure.lean

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Besicovitch
variable {X : Type*} [MetricSpace X]
def colorBallUnion (support : Finset SixPointIndex)
    (center : support → X)
    (radius : support → ℝ) (color : SixPointColor) : Set X :=
  ⋃ i : {i : support // i.1.1 = color}, Metric.ball (center i.1) (radius i.1)
variable [MeasurableSpace X] [OpensMeasurableSpace X]
end Besicovitch


