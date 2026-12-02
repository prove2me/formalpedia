-- Prove2me | solution 1 for Besicovitch.SixPointPacking.totalRadius_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:50:57.862227+00:00
-- url     : https://prove2.me/submissions/449f3771-8c1b-4309-b3ad-48937f663497

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Mathlib.Data.Finset.Lattice.Fold
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E} (packing : SixPointPacking configuration)
namespace Besicovitch.SixPointPacking
theorem _root_.solution : 0 ≤ packing.totalRadius := by
  exact Finset.sum_nonneg fun i _ ↦ (packing.radius i).property.1
end Besicovitch.SixPointPacking
