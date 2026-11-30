-- Prove2me | Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
-- name    : NRR_Multivalued_Separator_Complement
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:51:05.281277+00:00
-- url     : https://prove2.me/theorems/c58be723-01c1-5484-b364-e94a367d874c
-- title:
--   Complement
-- statement:
--   Definitions and structural lemmas for Complement, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Complement.lean

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
namespace NRR
structure TopBottomComplement
    (X : Type*) [TopologicalSpace X]
    (carrier : Set (X × SignedInterval)) where
  /-- The open lower region of the complement. -/
  lower : Set (X × SignedInterval)
  /-- The open upper region of the complement. -/
  upper : Set (X × SignedInterval)
  /-- The lower region is open. -/
  isOpen_lower : IsOpen lower
  /-- The upper region is open. -/
  isOpen_upper : IsOpen upper
  /-- The two regions are disjoint. -/
  disjoint_lower_upper : Disjoint lower upper
  /-- The complement of the prescribed carrier is exactly the union of the two regions. -/
  compl_eq : carrierᶜ = lower ∪ upper
  /-- The bottom boundary lies in the lower region. -/
  bottom_subset_lower : signedBottom X ⊆ lower
  /-- The top boundary lies in the upper region. -/
  top_subset_upper : signedTop X ⊆ upper
namespace TopBottomComplement
variable {X : Type*} [TopologicalSpace X]
variable {carrier : Set (X × SignedInterval)}
def toSeparator
    (D : TopBottomComplement X carrier)
    (hcarrier : IsClosed carrier) :
    TopBottomSeparator X where
  carrier := carrier
  isClosed_carrier := hcarrier
  lower := D.lower
  upper := D.upper
  isOpen_lower := D.isOpen_lower
  isOpen_upper := D.isOpen_upper
  disjoint_lower_upper := D.disjoint_lower_upper
  compl_eq := D.compl_eq
  bottom_subset_lower := D.bottom_subset_lower
  top_subset_upper := D.top_subset_upper
end TopBottomComplement
end NRR


