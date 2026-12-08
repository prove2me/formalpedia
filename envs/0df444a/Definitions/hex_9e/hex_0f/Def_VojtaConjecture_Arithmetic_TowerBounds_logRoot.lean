-- Prove2me | Definitions.hex_9e.hex_0f.Def_VojtaConjecture_Arithmetic_TowerBounds_logRoot
-- name    : VojtaConjecture_Arithmetic_TowerBounds_logRoot
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:51.753429+00:00
-- url     : https://prove2.me/theorems/9e0f486e-3101-5857-b95f-4bb51f399e2d
-- title:
--   Log root discriminant
-- statement:
--   The log of the absolute discriminant of a number field divided by its degree.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:332

import Mathlib
import Definitions.hex_f1.hex_41.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module TopologicalSpace Arithmetic.CompleteVarieties Variety

def logRoot (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F


