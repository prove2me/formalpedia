-- Prove2me | Definitions.hex_18.hex_74.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalRelRepFree
-- name    : Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalRelRepFree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:02:22.371564+00:00
-- url     : https://prove2.me/theorems/1874617d-22c4-4f6b-9bb8-5778b1106485
-- title:
--   Scal Rel Rep Free
-- statement:
--   Definitions and structural lemmas for Scal Rel Rep Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/ScalRelRepFree.lean

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_67.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_IsScalarRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end


