-- Prove2me | Definitions.hex_35.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExOmTOfSteps
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExOmTOfSteps
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:15:03.675373+00:00
-- url     : https://prove2.me/theorems/3500ff33-bca3-5813-8c0f-2a79abc6f298
-- title:
--   Ex Om TOf Steps
-- statement:
--   Definitions and structural lemmas for Ex Om TOf Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExOmTOfSteps.lean

import Mathlib
import Definitions.hex_08.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocExOf
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_0d.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibFour
import Definitions.hex_d6.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibInf
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
end PI.VolStabS


