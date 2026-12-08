-- Prove2me | Definitions.hex_33.hex_86.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivitySimpleDominant
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_PositivitySimpleDominant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:37.407602+00:00
-- url     : https://prove2.me/theorems/3386a60c-ef0c-5693-aa42-074f5e5f98a0
-- title:
--   Positivity with simple dominant roots
-- statement:
--   A conjunction of decision procedures for positivity and ultimate positivity when the dominant degree is zero.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:160

import Mathlib
import Definitions.hex_88.hex_ab.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivityDecisionOn
import Definitions.hex_4c.hex_e1.Def_SkolemPositivity_Arithmetic_Roth_Positivity_UltimatePositivityDecisionOn
import Definitions.hex_97.hex_ae.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Arithmetic.Roth.Subspace Polynomial

def PositivitySimpleDominant : Prop :=
  PositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0) ∧
    UltimatePositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0)


