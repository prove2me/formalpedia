-- Prove2me | Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
-- name    : NRR_Multivalued_Separator_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:50:03.770527+00:00
-- url     : https://prove2.me/theorems/2a374af1-d477-574b-9190-8edf2d60c853
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
namespace NRR
def signedBottom (X : Type*) :
    Set (X × SignedInterval) :=
  {z | z.2 = SignedInterval.left}
def signedTop (X : Type*) :
    Set (X × SignedInterval) :=
  {z | z.2 = SignedInterval.right}
structure TopBottomSeparator
    (X : Type*) [TopologicalSpace X] where
  /-- The closed carrier: the graph of the separating multifunction. -/
  carrier : Set (X × SignedInterval)
  /-- The carrier is closed. -/
  isClosed_carrier : IsClosed carrier
  /-- The open lower region of the complement. -/
  lower : Set (X × SignedInterval)
  /-- The open upper region of the complement. -/
  upper : Set (X × SignedInterval)
  /-- The lower region is open. -/
  isOpen_lower : IsOpen lower
  /-- The upper region is open. -/
  isOpen_upper : IsOpen upper
  /-- The lower and upper regions are disjoint. -/
  disjoint_lower_upper : Disjoint lower upper
  /-- The complement of the carrier is the union of the two regions. -/
  compl_eq : carrierᶜ = lower ∪ upper
  /-- The bottom boundary lies in the lower region. -/
  bottom_subset_lower : signedBottom X ⊆ lower
  /-- The top boundary lies in the upper region. -/
  top_subset_upper : signedTop X ⊆ upper
namespace TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
end TopBottomSeparator
end NRR


