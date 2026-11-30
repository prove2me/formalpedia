-- Prove2me | Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
-- name    : HardSphereGeometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:25:12.335063+00:00
-- url     : https://prove2.me/theorems/e2f4b8cc-280b-5128-84b7-99ea7a8a9425
-- title:
--   Hard Sphere Geometry
-- statement:
--   Definitions and structural lemmas for Hard Sphere Geometry, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereGeometry.lean

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option autoImplicit true
namespace HsVirial
open Set
open MeasureTheory
open intervalIntegral
open scoped Interval
noncomputable section
def hardSphereLens (s : ℝ) : ℝ :=
  Real.pi * (4 + s) * (2 - s) ^ 2 / 12
def hardSphereProductBallRegion (n : Nat) :
    Set (Fin n → HSPosition 3) :=
  {r | ∀ i, r i ∈ Metric.ball 0 1}
end
end HsVirial


