-- Prove2me | Definitions.hex_2d.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_WeightPositive
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_WeightPositive
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:59:52.787668+00:00
-- url     : https://prove2.me/theorems/2d49c699-c605-555e-be25-35a457750f5d
-- title:
--   Weight Positive
-- statement:
--   Definitions and structural lemmas for Weight Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/WeightPositive.lean

import Mathlib
import Definitions.hex_78.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DefFinWOf
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.UnitaryGroupMassFormula.CntFormula


