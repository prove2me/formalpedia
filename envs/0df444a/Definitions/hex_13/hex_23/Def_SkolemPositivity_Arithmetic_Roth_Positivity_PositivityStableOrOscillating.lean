-- Prove2me | Definitions.hex_13.hex_23.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivityStableOrOscillating
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_PositivityStableOrOscillating
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:29.833007+00:00
-- url     : https://prove2.me/theorems/1323c9c3-9604-5a40-8ed7-43897b15c67b
-- title:
--   Positivity for stable or oscillating classes
-- statement:
--   A conjunction of effective class dichotomy and decision procedures for positivity and ultimate positivity on stable or oscillating classes.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:155

import Mathlib
import Definitions.hex_0e.hex_ca.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassDichotomyEffective
import Definitions.hex_19.hex_d8.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsOscillatingClass
import Definitions.hex_4c.hex_08.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsStableClass
import Definitions.hex_88.hex_ab.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivityDecisionOn
import Definitions.hex_4c.hex_e1.Def_SkolemPositivity_Arithmetic_Roth_Positivity_UltimatePositivityDecisionOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Arithmetic.Roth.Subspace Polynomial

def PositivityStableOrOscillating : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q)


