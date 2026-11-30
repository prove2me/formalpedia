-- Prove2me | Definitions.hex_17.hex_24.Def_QuantumInfo_ForMathlib_IsMaximalSelfAdjoint
-- name    : QuantumInfo_ForMathlib_IsMaximalSelfAdjoint
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:25:19.151329+00:00
-- url     : https://prove2.me/theorems/1724cbc0-1c17-51a0-bfb6-f7a4cbf04729
-- title:
--   Identifying the self-adjoint scalars
-- statement:
--   The scalar interface used to identify the self-adjoint elements of the scalar algebra with the real scalars in matrix constructions.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/QuantumInfo/ForMathlib/IsMaximalSelfAdjoint.lean#L1-L64

import Mathlib.Analysis.RCLike.Basic

/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-!
# Maximal self-adjoint subrings

This file introduces the `IsMaximalSelfAdjoint R α` typeclass, which records that the
`TrivialStar` ring `R` carries the self-adjoint part of a star ring `α`. It bundles an
additive, `R`-linear map `selfadjMap : α →+ R` that inverts `algebraMap R α` on self-adjoint
elements. The guiding example is `R = ℝ`, `α = ℂ`: it lets a quantity such as the trace of a
Hermitian matrix be valued in `ℝ` instead of `ℂ`, reflecting that physical observables are
self-adjoint and take real expectation values.
-/

@[expose] public section

/-- `IsMaximalSelfAdjoint R α` witnesses that `R` is the maximal `TrivialStar` subring of the
star ring `α`, via an additive map `selfadjMap : α →+ R` collecting the self-adjoint part of
each element. This lets `HermitianMat.trace` return `𝕜` when `𝕜` already has a trivial star,
and the "clean" underlying type otherwise, e.g. `ℝ` when the input field is `ℂ`. -/
class IsMaximalSelfAdjoint (R : outParam Type*) (α : Type*) [Star α] [Star R] [CommSemiring R]
    [Semiring α] [TrivialStar R] [Algebra R α] where
  /-- The additive map sending an element of `α` to its self-adjoint part in `R`. -/
  selfadjMap : α →+ R
  /-- `selfadjMap` pulls scalar multiplication by `R` out of its argument. -/
  selfadj_smul : ∀ (r : R) (a : α), selfadjMap (r • a) = r * (selfadjMap a)
  /-- On self-adjoint elements, `selfadjMap` is a section of `algebraMap R α`. -/
  selfadj_algebra : ∀ {a : α}, IsSelfAdjoint a → algebraMap _ _ (selfadjMap a) = a

/-- Every `TrivialStar` `CommSemiring` is its own maximal self adjoints. -/
instance instTrivialStarIsMaximalSelfAdjoint {R} [Star R] [TrivialStar R] [CommSemiring R] :
    IsMaximalSelfAdjoint R R where
  selfadjMap := AddMonoidHom.id R
  selfadj_smul _ __ := rfl
  selfadj_algebra {_} _ := rfl

/-- ℝ is the maximal self adjoint elements over RCLike -/
instance instRCLikeIsMaximalSelfAdjoint {α} [RCLike α] : IsMaximalSelfAdjoint ℝ α where
  selfadjMap := RCLike.re
  selfadj_smul := RCLike.smul_re
  selfadj_algebra := RCLike.conj_eq_iff_re.mp

namespace IsMaximalSelfAdjoint

@[simp]
lemma RCLike_selfadjMap {α} [RCLike α] : (selfadjMap : α →+ ℝ) = RCLike.re := by
  rfl

end IsMaximalSelfAdjoint


