-- Prove2me | Definitions.hex_5d.hex_12.Def_ZhangCMISelfComm_selfCommutator
-- name    : ZhangCMISelfComm_selfCommutator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:33.010097+00:00
-- url     : https://prove2.me/theorems/5d1276da-af7e-5d8a-a841-175886c00c92
-- title:
--   Self-commutator $[X,X^\dagger]=XX^\dagger-X^\dagger X$
-- statement:
--   For a square complex matrix $X$, the self-commutator is $[X,X^\dagger]=XX^\dagger-X^\dagger X$ (p. 5).
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Section 2, p. 5

import Mathlib

open scoped Matrix

namespace ZhangCMISelfComm

/-- The self-commutator `[X, X†] = X X† − X† X` of a square matrix `X` (L. Zhang,
arXiv:1212.5023v2, Section 2, p. 5). -/
def selfCommutator {n : Type*} [Fintype n] (X : Matrix n n ℂ) : Matrix n n ℂ :=
  X * Xᴴ - Xᴴ * X

end ZhangCMISelfComm


