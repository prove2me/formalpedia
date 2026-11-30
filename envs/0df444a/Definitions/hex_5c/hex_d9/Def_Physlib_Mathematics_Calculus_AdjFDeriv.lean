-- Prove2me | Definitions.hex_5c.hex_d9.Def_Physlib_Mathematics_Calculus_AdjFDeriv
-- name    : Physlib_Mathematics_Calculus_AdjFDeriv
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:25:57.17413+00:00
-- url     : https://prove2.me/theorems/5cd98a6e-7477-5fe6-8afb-f37f3278ecbc
-- title:
--   Adjoint Fréchet derivative
-- statement:
--   The adjoint of the Fréchet derivative and the corresponding derivative predicate for maps between inner product spaces.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Mathematics/Calculus/AdjFDeriv.lean#L1-L352

import Definitions.hex_80.hex_33.Def_Physlib_Mathematics_InnerProductSpace_Adjoint
import Definitions.hex_05.hex_01.Def_Physlib_Mathematics_InnerProductSpace_Basic
import Definitions.hex_9e.hex_00.Def_Physlib_Mathematics_InnerProductSpace_Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-
Copyright (c) 2025 Tomas Skrivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomas Skrivan
-/

/-!

# Adjoint Fréchet derivative

  `adjFDeriv 𝕜 f x = (fderiv 𝕜 f x).adjoint`

The main purpose of defining `adjFDeriv` is to compute `gradient f x = adjFDeriv 𝕜 f x 1`.
The advantage of working with `adjFDeriv` is that we can formulate composition theorem.

The reason why we do not want to compute `fderiv` and then `adjoint` is that to compute `fderiv 𝕜 f`
or `adjoint f` we decompose `f = f₁ ∘ ... ∘ fₙ` and then apply composition theorem. The problem is
that this decomposition has to be done differently for `fderiv` and `adjoint`. The problem is
that when working with `fderiv` the natural product type is `X × Y` but when working with `adjoint`
the natural product is `WithLp 2 (X × Y)`.
For example:
-/

@[expose] public section

noncomputable section

variable
  {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [InnerProductSpace' 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [InnerProductSpace' 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [InnerProductSpace' 𝕜 G]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [CompleteSpace U]

variable (𝕜) in
/-- Adjoint Fréchet derivative

  `adjFDeriv 𝕜 f x = (fderiv 𝕜 f x).adjoint`

The main purpose of this function is to compute `gradient f x = adjFDeriv 𝕜 f x 1`. We provide
easy to use API to compute `adjFDeriv`.
-/
noncomputable
def adjFDeriv (f : E → F) (x : E) (dy : F) : E := adjoint 𝕜 (fderiv 𝕜 f x) dy

variable (𝕜) in
/-- Function `f` has adjoint Fréchet derivative `f'` at `x`

  `f' = adjFDeriv 𝕜 f x = (fderiv 𝕜 f x).adjoint`

The main purpose is to compute `gradient f x = f' 1 = adjFDeriv 𝕜 f x 1`.

This structure is analogous to `HasFDerivAt` and it is often easier to use as theorems for
`HasAdjFDeriv` do not require differentiability assumptions unlike theorems for `adjFDeriv`.
-/
@[fun_prop]
structure HasAdjFDerivAt (f : E → F) (f' : F → E) (x : E) where
  differentiableAt : DifferentiableAt 𝕜 f x
  hasAdjoint_fderiv : HasAdjoint 𝕜 (fderiv 𝕜 f x) f'

attribute [fun_prop] HasAdjFDerivAt.differentiableAt


