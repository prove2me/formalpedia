-- Prove2me | Definitions.hex_b1.hex_ff.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivityTame
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_PositivityTame
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:39.83548+00:00
-- url     : https://prove2.me/theorems/b1ff5a8c-9441-56d6-a022-08b1e785042e
-- title:
--   Positivity for tame classes
-- statement:
--   A conjunction of effective class dichotomy and decision procedures for positivity and ultimate positivity on tame classes.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:164

import Mathlib
import Definitions.hex_0e.hex_ca.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassDichotomyEffective
import Definitions.hex_3f.hex_cf.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsTameClass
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

def PositivityTame : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsTameClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsTameClass β Q)


