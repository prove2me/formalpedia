-- Prove2me | Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
-- name    : NRR_Multivalued_ZeroSet
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:50:43.984224+00:00
-- url     : https://prove2.me/theorems/231fe74d-fcb0-542f-8e7e-3cf2f4b75a32
-- title:
--   Zero Set
-- statement:
--   Definitions and structural lemmas for Zero Set, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
namespace NRR
variable {X : Type*} [TopologicalSpace X]
namespace NiceMV
def Zero (φ : NiceMV X) (x : X) (y : SignedInterval) : Prop :=
  φ.eval x y = 0
def zeroSet (φ : NiceMV X) : Set (X × SignedInterval) :=
  {z | φ.Zero z.1 z.2}
def zeroFiber (φ : NiceMV X) (x : X) : Set SignedInterval :=
  {y | φ.Zero x y}
end NiceMV
end NRR


