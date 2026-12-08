-- Prove2me | Definitions.hex_91.hex_9b.Def_UniformBombieriLang_UniformBounds_GeneralPosition_CutOutInWeight_v2
-- name    : UniformBombieriLang_UniformBounds_GeneralPosition_CutOutInWeight_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:19.983043+00:00
-- url     : https://prove2.me/theorems/919b11f5-9caa-5824-9624-50c7ea68381c
-- title:
--   Cut out by bounded-degree polynomials
-- statement:
--   A predicate saying $X$ is the common zero set of polynomials of total degree at most $\delta$.
-- source:
--   alpo.ge/statements_only, UniformBombieriLang.lean:66

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformBombieriLang
noncomputable section
namespace UniformBounds.GeneralPosition
open MvPolynomial IntermediateField
section
variable {k : Type} [Field k] {N : ℕ}

def CutOutInWeight (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}


