-- Prove2me | Definitions.hex_29.hex_da.Def_VojtaConjecture_Arithmetic_TowerBounds_vojtaBothDegrees_2
-- name    : VojtaConjecture_Arithmetic_TowerBounds_vojtaBothDegrees_2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:08.595613+00:00
-- url     : https://prove2.me/theorems/29da14e6-4fdc-5550-90fd-d63c7050dc79
-- title:
--   Vojta statement for both degrees
-- statement:
--   The both-degrees Vojta statement, restated as a named proposition.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:378

import Mathlib
import Definitions.hex_24.hex_45.Def_VojtaConjecture_Arithmetic_TowerBounds_VojtaBothDegrees

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module TopologicalSpace Arithmetic.CompleteVarieties Variety
open Arithmetic.VojtaInequality.SchemeSetting (IsRegularAt)

def vojtaBothDegrees : Prop := VojtaBothDegrees


