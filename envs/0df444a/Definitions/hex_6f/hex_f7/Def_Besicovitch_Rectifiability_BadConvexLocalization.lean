-- Prove2me | Definitions.hex_6f.hex_f7.Def_Besicovitch_Rectifiability_BadConvexLocalization
-- name    : Besicovitch_Rectifiability_BadConvexLocalization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:06:10.169001+00:00
-- url     : https://prove2.me/theorems/6ff7ac93-c1da-5251-8cfc-1e67ebe03680
-- title:
--   Bad Convex Localization
-- statement:
--   Definitions and structural lemmas for Bad Convex Localization, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexLocalization.lean

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Bornology Set
namespace Besicovitch
section Metric
variable {X : Type*} [PseudoMetricSpace X]
def touchingBadConvexSets (p : ℝ)
    (chosen : Set (Set X))
    (C : Set X) : Set (Set X) :=
  {V | V ∈ chosen ∧ (diameterThickening p V ∩ C).Nonempty}
end Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
end Besicovitch


