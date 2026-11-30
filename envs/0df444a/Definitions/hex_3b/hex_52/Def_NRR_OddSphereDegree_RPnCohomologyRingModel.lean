-- Prove2me | Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
-- name    : NRR_OddSphereDegree_RPnCohomologyRingModel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:12:30.369037+00:00
-- url     : https://prove2.me/theorems/3b520442-d0d1-5365-b426-bdb4c3f7e517
-- title:
--   RPn Cohomology Ring Model
-- statement:
--   Definitions and structural lemmas for RPn Cohomology Ring Model, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Finrank
set_option autoImplicit true
open Polynomial
namespace SphereOddDegree
noncomputable def RPnCohomologyRingModel (n : ℕ) : Type :=
  (ZMod 2)[X] ⧸ (Ideal.span {(X : (ZMod 2)[X]) ^ (n + 1)})
noncomputable instance (n : ℕ) : CommRing (RPnCohomologyRingModel n) := by
  unfold RPnCohomologyRingModel; infer_instance
noncomputable instance (n : ℕ) : Algebra (ZMod 2) (RPnCohomologyRingModel n) := by
  unfold RPnCohomologyRingModel; infer_instance
noncomputable def modelAlpha (n : ℕ) : RPnCohomologyRingModel n :=
  Ideal.Quotient.mk _ X
end SphereOddDegree


