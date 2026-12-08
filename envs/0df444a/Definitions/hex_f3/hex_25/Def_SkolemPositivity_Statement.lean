-- Prove2me | Definitions.hex_f3.hex_25.Def_SkolemPositivity_Statement
-- name    : SkolemPositivity_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:02.985483+00:00
-- url     : https://prove2.me/theorems/f325075e-fcaf-5812-9b63-2df6b7ff5cff
-- title:
--   Skolem positivity statement
-- statement:
--   A conjunction of statements about class forms, sign thresholds, and decision procedures for positivity of linear recurrences.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:201

import Mathlib
import Definitions.hex_16.hex_03.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassFormCount
import Definitions.hex_83.hex_b5.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassFormExists
import Definitions.hex_89.hex_ac.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivityOrderFive
import Definitions.hex_33.hex_86.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivitySimpleDominant
import Definitions.hex_13.hex_23.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivityStableOrOscillating
import Definitions.hex_b1.hex_ff.Def_SkolemPositivity_Arithmetic_Roth_Positivity_PositivityTame
import Definitions.hex_e8.hex_ee.Def_SkolemPositivity_Arithmetic_Roth_Positivity_SignThresholdEffective
import Definitions.hex_16.hex_b0.Def_SkolemPositivity_Arithmetic_Roth_Positivity_positivitySimple
import Definitions.hex_95.hex_ea.Def_SkolemPositivity_Arithmetic_Roth_Positivity_simpleListDominant
import Definitions.hex_ab.hex_b5.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ultimatePositivitySimple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity

def Statement : Prop :=
  Arithmetic.Roth.Positivity.ClassFormExists ∧
  Arithmetic.Roth.Positivity.ClassFormCount ∧
  Arithmetic.Roth.Positivity.SignThresholdEffective ∧
  Arithmetic.Roth.Positivity.PositivityStableOrOscillating ∧
  Arithmetic.Roth.Positivity.PositivityTame ∧
  Arithmetic.Roth.Positivity.PositivitySimpleDominant ∧
  Arithmetic.Roth.Positivity.PositivityOrderFive ∧
  Arithmetic.Roth.Positivity.simpleListDominant ∧
  Arithmetic.Roth.Positivity.positivitySimple ∧
  Arithmetic.Roth.Positivity.ultimatePositivitySimple


