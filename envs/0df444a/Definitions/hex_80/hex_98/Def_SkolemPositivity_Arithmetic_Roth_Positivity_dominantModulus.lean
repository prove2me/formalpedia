-- Prove2me | Definitions.hex_80.hex_98.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantModulus
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_dominantModulus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:15.972578+00:00
-- url     : https://prove2.me/theorems/80985278-fcdf-575c-b5e3-5fa278e4581c
-- title:
--   Dominant modulus
-- statement:
--   The largest absolute value among the bases.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:78

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def dominantModulus {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)


