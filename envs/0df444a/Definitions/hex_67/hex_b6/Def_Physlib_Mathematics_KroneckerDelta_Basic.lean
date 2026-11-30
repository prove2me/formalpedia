-- Prove2me | Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
-- name    : Physlib_Mathematics_KroneckerDelta_Basic
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:11:19.768059+00:00
-- url     : https://prove2.me/theorems/67b626de-ddab-5a29-9c0a-aec73f142398
-- title:
--   Kronecker delta
-- statement:
--   The Kronecker delta takes value one on equal indices and zero on distinct indices. The library supplies its basic algebraic identities.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Mathematics/KroneckerDelta/Basic.lean#L1-L215

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory J. Loges
-/

/-!

# Kronecker delta

## i. Overview

This module defines the Kronecker delta `kroneckerDelta i j` (notation `δ[i,j]`), equal to
`1` when `i = j` and `0` otherwise, together with its behaviour under scalar multiplication,
symmetrization, and finite sums. It also defines the `generalizedKroneckerDelta`, the
determinant of a matrix of Kronecker deltas.

## ii. Key results

- `kroneckerDelta` : the Kronecker delta on a type with decidable equality.
- `generalizedKroneckerDelta` : the determinant form `det (δ[μᵢ, νⱼ])`.

## iii. Table of contents

- A. The Kronecker delta
- B. Conditions for smul to vanish
- C. Symmetrization
- D. Sums
- E. The generalized Kronecker delta

## iv. References

* None.
-/

@[expose] public section

namespace KroneckerDelta

variable {α M : Type*} [DecidableEq α]

/-!

## A. The Kronecker delta

-/

/-- The Kronecker delta function, `ite (i = j) 1 0`. -/
def kroneckerDelta (i j : α) : ℕ := if i = j then 1 else 0

@[inherit_doc]
notation "δ[" i "," j "]" => kroneckerDelta i j

/-!

## B. Conditions for smul to vanish

-/

/-!

## C. Symmetrization

-/

/-!

## D. Sums

-/

/-!

## E. The generalized Kronecker delta

-/

section Generalized

open Matrix

/-- Integer-valued Kronecker entry via the existing `kroneckerDelta`. -/
local notation "δℤ" => (fun ρ σ => ((kroneckerDelta ρ σ : ℕ) : ℤ))

end Generalized

end KroneckerDelta


