-- Prove2me | Definitions.hex_e6.hex_97.Def_SkolemProblem_Arithmetic_Roth_Subspace_skolemZerosPeriodic_explicit
-- name    : SkolemProblem_Arithmetic_Roth_Subspace_skolemZerosPeriodic_explicit
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:36.540725+00:00
-- url     : https://prove2.me/theorems/e697c175-e245-57dd-974a-46e490528701
-- title:
--   Explicit period for Skolem zeros
-- statement:
--   The statement that zeros of recurrences are periodic using a specified period function and the explicit bound function.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:114

import Mathlib
import Definitions.hex_2a.hex_cc.Def_Common_Arithmetic_Roth_Subspace_skolemPeriod
import Definitions.hex_95.hex_89.Def_SkolemProblem_Arithmetic_Roth_Subspace_SkolemZerosPeriodic
import Definitions.hex_6b.hex_2c.Def_SkolemProblem_Arithmetic_Roth_Subspace_skolemExplicit_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem
namespace Arithmetic.Roth.Subspace

def skolemZerosPeriodic_explicit : Prop := SkolemZerosPeriodic Common.Arithmetic.Roth.Subspace.skolemPeriod skolemExplicit


