-- Prove2me | Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
-- name    : NRR_OddSphereDegree_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:11:13.661301+00:00
-- url     : https://prove2.me/theorems/4f21bc7a-dded-5543-832f-3b5b0d31ffa2
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Basic.lean

import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option autoImplicit true
noncomputable section
open Metric
namespace SphereOddDegree
abbrev Sphere (n : ℕ) : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ))
def IsOddMap {n : ℕ} (f : C(Sphere n, Sphere n)) : Prop :=
  ∀ x : Sphere n, f (-x) = - f x
end SphereOddDegree


