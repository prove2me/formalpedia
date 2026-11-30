-- Prove2me | Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
-- name    : NRR_Multivalued_Nice
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:49:51.901926+00:00
-- url     : https://prove2.me/theorems/9b0c02f7-559c-52f4-85cd-6091e48d36eb
-- title:
--   Nice
-- statement:
--   Definitions and structural lemmas for Nice, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Nice.lean

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
namespace NRR
variable {X : Type*} [TopologicalSpace X]
structure NiceMV (X : Type*) [TopologicalSpace X] where
  /-- The bundled continuous scalar observable on `X × SignedInterval`. -/
  evalMap : C(X × SignedInterval, ℝ)
  /-- The observable is strictly negative at the left endpoint `-1`. -/
  left_neg : ∀ x : X, evalMap (x, SignedInterval.left) < 0
  /-- The observable is strictly positive at the right endpoint `1`. -/
  right_pos : ∀ x : X, 0 < evalMap (x, SignedInterval.right)
namespace NiceMV
def eval (φ : NiceMV X) (x : X) (y : SignedInterval) : ℝ :=
  φ.evalMap (x, y)
def ofFunction
    (f : X → SignedInterval → ℝ)
    (hf : Continuous fun z : X × SignedInterval => f z.1 z.2)
    (hleft : ∀ x, f x SignedInterval.left < 0)
    (hright : ∀ x, 0 < f x SignedInterval.right) :
    NiceMV X where
  evalMap := ContinuousMap.mk (fun z => f z.1 z.2) hf
  left_neg := hleft
  right_pos := hright
end NiceMV
end NRR


