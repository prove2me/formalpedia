-- Prove2me | Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
-- name    : NRR_Multivalued_SignedInterval
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:49:05.103052+00:00
-- url     : https://prove2.me/theorems/ba7b76c5-2657-583e-b17c-6e0d022762cf
-- title:
--   Signed Interval
-- statement:
--   Definitions and structural lemmas for Signed Interval, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
set_option autoImplicit true
namespace NRR
abbrev SignedInterval := Set.Icc (-1 : ℝ) 1
namespace SignedInterval
def left : SignedInterval :=
  ⟨-1, by constructor <;> norm_num⟩
def right : SignedInterval :=
  ⟨1, by constructor <;> norm_num⟩
def center : SignedInterval :=
  ⟨0, by constructor <;> norm_num⟩
def coord : SignedInterval → ℝ := fun y => y.1
instance : Nonempty SignedInterval := ⟨center⟩
instance : ConnectedSpace SignedInterval where
  toPreconnectedSpace := Subtype.preconnectedSpace isPreconnected_Icc
  toNonempty := inferInstance
def vertical (X : Type*) (x : X) : SignedInterval → X × SignedInterval :=
  fun y => (x, y)
end SignedInterval
end NRR


