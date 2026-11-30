-- Prove2me | Definitions.hex_07.hex_ba.Def_HardSphereClosePair
-- name    : HardSphereClosePair
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:29:07.785522+00:00
-- url     : https://prove2.me/theorems/07ba190d-b33e-5461-a606-50112b2f9c80
-- title:
--   Hard Sphere Close Pair
-- statement:
--   Definitions and structural lemmas for Hard Sphere Close Pair, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit true
namespace HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
abbrev HS3 := HSPosition 3
abbrev HS2 := HSPosition 2
def testSplit3 : HS3 ≃ᵐ (ℝ × HS2) := by
  let e0 := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e2 := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  exact e0.trans (e1.trans e2)
def testAxis3 (s : ℝ) (y : HS2) : HS3 := testSplit3.symm (s, y)
def testAxisIntersection (s : ℝ) : Set (ℝ × HS2) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧
    (p.1 - s) ^ 2 + ‖p.2‖ ^ 2 < 1}
def testSectionRadius (s t : ℝ) : ℝ :=
  min (Real.sqrt (max 0 (1 - t ^ 2)))
    (Real.sqrt (max 0 (1 - (t - s) ^ 2)))
def testPairBlock (x : Fin 2 × Fin 3 → ℝ) (i : Fin 2) : HS3 :=
  MeasurableEquiv.toLp 2 (Fin 3 → ℝ) (fun a => x (i, a))
def testPairDifferencePositionMap (p : HS3 × HS3) : HS3 × HS3 :=
  Prod.swap (hardSpherePairCoordinateEquiv.symm
    (hardSpherePairDifferenceLinearMap (hardSpherePairCoordinateEquiv p)))
def testClosePairDifferenceRegion : Set (HS3 × HS3) :=
  {p | p.1 ∈ ball (0 : HS3) 1 ∧ p.2 ∈ ball (0 : HS3) 1 ∧
    p.1 + p.2 ∈ ball (0 : HS3) 1}
end
end HsVirial


