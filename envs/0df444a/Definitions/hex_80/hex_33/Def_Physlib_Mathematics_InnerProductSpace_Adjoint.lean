-- Prove2me | Definitions.hex_80.hex_33.Def_Physlib_Mathematics_InnerProductSpace_Adjoint
-- name    : Physlib_Mathematics_InnerProductSpace_Adjoint
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:25:31.764979+00:00
-- url     : https://prove2.me/theorems/80331d83-adc7-54a5-bbc4-5282a8d14dd0
-- title:
--   Adjoints in the generalized inner product interface
-- statement:
--   The adjoint API for maps between spaces with the generalized inner product structure, including its relation to continuous linear maps.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Mathematics/InnerProductSpace/Adjoint.lean#L1-L150

import Definitions.hex_05.hex_01.Def_Physlib_Mathematics_InnerProductSpace_Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-
Copyright (c) 2025 Tomas Skrivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomas Skrivan
-/

/-!

# Adjoint of a linear map

This module defines the adjoint of a linear map `f : E → F` where
`E` and `F` carry the instances of `InnerProductSpace'` over a field `𝕜`.

This is a generalization of the usual adjoint defined on `InnerProductSpace` for
continuous linear maps.

-/

@[expose] public section

variable {𝕜 : Type*} {E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [InnerProductSpace' 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [InnerProductSpace' 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [InnerProductSpace' 𝕜 G]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

variable (𝕜) in
/-- Adjoint of a linear map `f` such that `∀ x y, ⟪adjoint 𝕜 f y, x⟫ = ⟪y, f x⟫`.

This computes adjoint of a linear map the same way as `ContinuousLinearMap.adjoint` but it is
defined over `InnerProductSpace'`, which is a generalization of `InnerProductSpace` that provides
instances for products and function types. These instances make it easier to perform computations
compared to using the standard `InnerProductSpace` class.
-/
structure HasAdjoint (f : E → F) (f' : F → E) where
  adjoint_inner_left (x : E) (y : F) : ⟪f' y, x⟫ = ⟪y, f x⟫

open Classical in
variable (𝕜) in
@[inherit_doc HasAdjoint]
noncomputable
def adjoint (f : E → F) :=
  if h : ∃ f', HasAdjoint 𝕜 f f' then
    choose h
  else 0


