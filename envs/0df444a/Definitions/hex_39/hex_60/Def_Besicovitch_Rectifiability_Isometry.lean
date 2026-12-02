-- Prove2me | Definitions.hex_39.hex_60.Def_Besicovitch_Rectifiability_Isometry
-- name    : Besicovitch_Rectifiability_Isometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:13:54.551401+00:00
-- url     : https://prove2.me/theorems/39608f42-0bdf-5605-a58a-93baa53869ee
-- title:
--   Isometry
-- statement:
--   Definitions and structural lemmas for Isometry, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Isometry.lean

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
namespace Besicovitch
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
end Besicovitch


