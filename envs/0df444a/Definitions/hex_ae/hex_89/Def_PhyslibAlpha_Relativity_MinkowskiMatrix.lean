-- Prove2me | Definitions.hex_ae.hex_89.Def_PhyslibAlpha_Relativity_MinkowskiMatrix
-- name    : PhyslibAlpha_Relativity_MinkowskiMatrix
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:25:35.954132+00:00
-- url     : https://prove2.me/theorems/ae8976dc-07e0-5159-9065-b32f7962fec1
-- title:
--   Integer Minkowski matrix
-- statement:
--   The Minkowski signature matrix with integer entries, suitable for direct evaluation of its finite coordinates in Lean.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/PhyslibAlpha/Relativity/MinkowskiMatrix.lean#L1-L94

import Definitions.hex_1f.hex_93.Def_Physlib_Relativity_MinkowskiMatrix
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NoncommRing

/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/

/-!
# The Minkowski matrix over the integers

The Minkowski matrix with integer entries, so that the kernel can evaluate it.

## i. Overview

The entries of `minkowskiMatrix` are integers, but it is a matrix over `ℝ`, and the kernel
cannot evaluate arithmetic in `ℝ`. Statements which a decision procedure has to evaluate are
therefore stated with `minkowskiMatrixZ`, the same diagonal matrix `diag(1, -1, …, -1)` taken
over `ℤ`. The bridge back is `minkowskiMatrixZ.cast_apply`, which casts an entry to the
corresponding entry of `minkowskiMatrix`; the remaining lemmas are the entry values and the
symmetry, matching the `minkowskiMatrix` API.

## ii. Key results

- `minkowskiMatrixZ` : the Minkowski matrix over `ℤ`.
- `minkowskiMatrixZ.cast_apply` : its cast to `ℝ` is `minkowskiMatrix`, entry by entry.
- `minkowskiMatrixZ.inl_0_inl_0`, `minkowskiMatrixZ.inr_i_inr_i`,
  `minkowskiMatrixZ.off_diag_zero` : the entries.
- `minkowskiMatrixZ.comm` : it is symmetric.

## iii. Table of contents

- A. The Minkowski matrix over the integers

## iv. References

The real Minkowski matrix and its API are in `Physlib.Relativity.MinkowskiMatrix`.

-/

@[expose] public section

open Matrix

/-!

## A. The Minkowski matrix over the integers

-/

/-- The Minkowski matrix over the integers, `diag(1, -1, -1, ...)` in `ℤ`. Its cast to `ℝ` is
  `minkowskiMatrix`, by `minkowskiMatrixZ.cast_apply`. -/
def minkowskiMatrixZ {d : ℕ} : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℤ :=
  diagonal (Sum.elim 1 (-1))


