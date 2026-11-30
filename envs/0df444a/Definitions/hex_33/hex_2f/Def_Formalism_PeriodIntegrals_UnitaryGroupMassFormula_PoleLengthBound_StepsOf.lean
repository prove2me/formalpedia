-- Prove2me | Definitions.hex_33.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_StepsOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_StepsOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:00:17.145541+00:00
-- url     : https://prove2.me/theorems/332f902f-a911-5cc3-93e5-2ede2185b6da
-- title:
--   Steps Of
-- statement:
--   Definitions and structural lemmas for Steps Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/StepsOf.lean

import Definitions.hex_43.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_AALeAAp
import Definitions.hex_74.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Assemble
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
import Definitions.hex_8c.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PiBallFrom
import Definitions.hex_0b.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Closed
import Definitions.hex_df.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Taylor
import Definitions.hex_0f.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PiLenHolds
import Definitions.hex_56.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FiltLenF
import Definitions.hex_91.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumAntidiagonalTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
namespace PI.PoleLengthCount
end PI.PoleLengthCount


