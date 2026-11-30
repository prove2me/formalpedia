-- Prove2me | Definitions.hex_f2.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_Contour
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_Contour
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:24:53.476186+00:00
-- url     : https://prove2.me/theorems/f2cc5dde-5725-4078-b4ea-160b5803ea6b
-- title:
--   Contour
-- statement:
--   Definitions and structural lemmas for Contour, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExplicitFormula/Contour.lean

import Mathlib
import Definitions.hex_54.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_GoodHeightExists
import Definitions.hex_ec.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_ExplicitFormulaFromGluing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.EF
open Complex Filter Topology Set DirichletCharacter
end PI.EF


