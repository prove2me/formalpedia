-- Prove2me | Definitions.hex_b3.hex_d5.Def_VojtaConjecture_Arithmetic_TowerBounds_vojtaExplicit
-- name    : VojtaConjecture_Arithmetic_TowerBounds_vojtaExplicit
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:05:31.856276+00:00
-- url     : https://prove2.me/theorems/b3d59dcf-32ea-5b5e-b913-cf734b38ffa1
-- title:
--   Explicit Vojta with specific tower bounds
-- statement:
--   The explicit Vojta statement instantiated with the five-fold and three-fold tower bounds.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:375

import Mathlib
import Definitions.hex_5d.hex_36.Def_VojtaConjecture_Arithmetic_TowerBounds_VojtaExplicitWith
import Definitions.hex_fb.hex_2a.Def_VojtaConjecture_Arithmetic_VojtaInequality_SharpForm_fiveExponentials
import Definitions.hex_ef.hex_8f.Def_VojtaConjecture_Arithmetic_VojtaInequality_SharpForm_threeFold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module TopologicalSpace Arithmetic.VojtaInequality.EffectiveForm Arithmetic.CompleteVarieties Variety
open Arithmetic.VojtaInequality.SchemeSetting (IsRegularAt)
open Arithmetic.VojtaInequality.SharpForm

open Arithmetic.VojtaInequality.SchemeSetting in
def vojtaExplicit : Prop := VojtaExplicitWith fiveExponentials threeFold


