-- Prove2me | Definitions.hex_f0.hex_0d.Def_HardSphereCompound
-- name    : HardSphereCompound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:28:36.633134+00:00
-- url     : https://prove2.me/theorems/f00d9e90-1b3e-52c6-b876-561ba162960d
-- title:
--   Hard Sphere Compound
-- statement:
--   Definitions and structural lemmas for Hard Sphere Compound, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
set_option autoImplicit true
namespace HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
abbrev HardSphereForkTriple (k : Nat) := Fin k × Fin k × Fin k
def hardSphereForkSupport {k : Nat} (f : HardSphereForkTriple k) : Finset (Fin k) :=
  {f.1, f.2.1, f.2.2}
def hardSphereForkEventOfTriple {k : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) (f : HardSphereForkTriple k) :
    Set (HardSphereConfiguration k 3) :=
  hardSphereForkEvent T f.1 f.2.1 f.2.2
def hardSphereForkPacking {k : Nat}
    (T : Finset (Sym2 (Fin k))) (P : Finset (HardSphereForkTriple k)) : Prop :=
  (∀ f ∈ P, hardSphereFork T f.1 f.2.1 f.2.2) ∧
    (∀ f ∈ P, ∀ g ∈ P, f ≠ g →
      ∀ x, x ∈ hardSphereForkSupport f →
        x ∈ hardSphereForkSupport g → False)
def hardSphereForkAvoidanceRegion {k : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) (P : Finset (HardSphereForkTriple k)) :
    Set (HardSphereConfiguration k 3) :=
  ⋂ f ∈ P, (hardSphereForkEventOfTriple T f)ᶜ
def hardSphereForkPackingSeparatedRegion {k : Nat} [NeZero k]
    (P : Finset (HardSphereForkTriple k)) :
    Set (HardSphereConfiguration k 3) :=
  {r | ∀ f ∈ P,
    hardSphereForkRelativePair r f.1 f.2.1 f.2.2 ∈
      hardSphereSeparatedPairRegion}
noncomputable def hardSphereForkPackings {k : Nat}
    (T : Finset (Sym2 (Fin k))) :
    Finset (Finset (HardSphereForkTriple k)) := by
  classical
  exact (Finset.univ.powerset).filter (hardSphereForkPacking T)
noncomputable def hardSphereNu {k : Nat}
    (T : Finset (Sym2 (Fin k))) : Nat :=
  (hardSphereForkPackings T).sup Finset.card
end
end HsVirial


