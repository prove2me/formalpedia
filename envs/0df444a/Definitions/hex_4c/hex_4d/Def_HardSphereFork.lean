-- Prove2me | Definitions.hex_4c.hex_4d.Def_HardSphereFork
-- name    : HardSphereFork
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:24:11.660704+00:00
-- url     : https://prove2.me/theorems/4c4de5f3-9be6-52ee-a14f-491900772a6d
-- title:
--   Hard Sphere Fork
-- statement:
--   Definitions and structural lemmas for Hard Sphere Fork, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
set_option autoImplicit true
namespace HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
def hardSphereFork {k : Nat} (T : Finset (Sym2 (Fin k)))
    (a b c : Fin k) : Prop :=
  a < b ∧ b < c ∧ s(a, b) ∈ T ∧ s(a, c) ∈ T
def hardSphereKappa : ℝ :=
  letI : Fintype (Fin 3) := Fin.fintype 3
  (volume : Measure (HSPosition 3)).real (ball (0 : HSPosition 3) 1)
def hardSphereTreeRegion {k : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) : Set (HardSphereConfiguration k 3) :=
  {r | ∀ e ∈ T, hardSphereActiveExact r e = true}
def hardSphereForkEvent {k : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) (_a b c : Fin k) : Set (HardSphereConfiguration k 3) :=
  hardSphereTreeRegion T ∩ {r |
    ‖hardSpherePosition r b - hardSpherePosition r c‖ < (1 : ℝ)}
end
end HsVirial


