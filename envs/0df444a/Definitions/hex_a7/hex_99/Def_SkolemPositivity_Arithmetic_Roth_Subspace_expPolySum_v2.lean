-- Prove2me | Definitions.hex_a7.hex_99.Def_SkolemPositivity_Arithmetic_Roth_Subspace_expPolySum_v2
-- name    : SkolemPositivity_Arithmetic_Roth_Subspace_expPolySum_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:13.251836+00:00
-- url     : https://prove2.me/theorems/a7992830-ab38-54b2-956e-6de6a415fc68
-- title:
--   Exponential polynomial sum
-- statement:
--   The sum over $i$ of $P_i(k) \alpha_i^k$ for a family of polynomials and bases.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:34

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Polynomial

def expPolySum {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k


