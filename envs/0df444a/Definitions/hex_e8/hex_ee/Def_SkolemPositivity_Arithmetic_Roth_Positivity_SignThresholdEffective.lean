-- Prove2me | Definitions.hex_e8.hex_ee.Def_SkolemPositivity_Arithmetic_Roth_Positivity_SignThresholdEffective
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_SignThresholdEffective
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:39.427486+00:00
-- url     : https://prove2.me/theorems/e8eeda05-f1e1-5f9d-9887-c65b946e8af1
-- title:
--   Effective sign threshold
-- statement:
--   A statement that a computable sign threshold function exists.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:131

import Mathlib
import Definitions.hex_2f.hex_f8.Def_SkolemPositivity_Arithmetic_Roth_Positivity_SignThresholdWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Arithmetic.Roth.Subspace Polynomial

def SignThresholdEffective : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ SignThresholdWith N


