-- Prove2me | Definitions.hex_9e.hex_00.Def_Physlib_Mathematics_InnerProductSpace_Calculus
-- name    : Physlib_Mathematics_InnerProductSpace_Calculus
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:25:31.681684+00:00
-- url     : https://prove2.me/theorems/9e004a8a-891e-510f-a257-714558a9ada0
-- title:
--   Calculus on generalized inner product spaces
-- statement:
--   Calculus lemmas for vector spaces using the generalized inner product interface and their assigned normed space structure.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Mathematics/InnerProductSpace/Calculus.lean#L1-L54

import Definitions.hex_05.hex_01.Def_Physlib_Mathematics_InnerProductSpace_Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-
Copyright (c) 2025 Tomas Skrivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomas Skrivan
-/

/-!

# Generalization of calculus results to `InnerProductSpace'`
-/

@[expose] public section

variable {𝕜 : Type*} {E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [InnerProductSpace' ℝ F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [InnerProductSpace' 𝕜 G]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

open InnerProductSpace'

/-- Derivative of the inner product for the instance `InnerProductSpace'`. -/
noncomputable def fderivInnerCLM' [InnerProductSpace' ℝ E] (p : E × E) : E × E →L[ℝ] ℝ :=
  isBoundedBilinearMap_inner'.deriv p


