-- Prove2me | Definitions.hex_a7.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_VolumeUnipotentOfSteps
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_VolumeUnipotentOfSteps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:37.307444+00:00
-- url     : https://prove2.me/theorems/a740c7ea-fa6b-42a2-8cb1-b85625abb84f
-- title:
--   Volume Unipotent Of Steps
-- statement:
--   Definitions and structural lemmas for Volume Unipotent Of Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/VolumeUnipotentOfSteps.lean

import Mathlib
import Definitions.hex_36.hex_54.Def_Formalism_PeriodIntegrals_VolSemiDirect
import Definitions.hex_5c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ClosedStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
end PI.VolSemiDirect.W


