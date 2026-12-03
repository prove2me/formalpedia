-- Prove2me | Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T07:06:48.968431+00:00
-- url     : https://prove2.me/theorems/d6ed9090-6a03-5805-bf2c-564597453dc1
-- title:
--   Tr Dual
-- statement:
--   Definitions and structural lemmas for Tr Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/TrDual.lean

import Mathlib
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.CntNotIntW


