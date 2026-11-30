-- Prove2me | Definitions.hex_5e.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormRepChange
-- name    : Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormRepChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:25:30.094896+00:00
-- url     : https://prove2.me/theorems/5e0bdd73-221e-5e91-bb3d-3b572a77c2d5
-- title:
--   Norm Rep Change
-- statement:
--   Definitions and structural lemmas for Norm Rep Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/NormRepChange.lean

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_3c.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NormRepMoveOfSteps
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_f7.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_StepGram
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_b1.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_GlobEntry
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
import Definitions.hex_35.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXFinsetSum
import Definitions.hex_4d.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_TraceIntOfMulDd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


