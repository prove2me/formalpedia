-- Prove2me | Definitions.hex_06.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Assembly
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Assembly
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:23.584036+00:00
-- url     : https://prove2.me/theorems/068bdbe8-dcc9-5489-b367-f584cbf3c458
-- title:
--   Assembly
-- statement:
--   Definitions and structural lemmas for Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/Assembly.lean

import Definitions.hex_f2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenBaseOf
import Definitions.hex_97.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseMemHK
import Definitions.hex_56.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FiltLenF
import Definitions.hex_91.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumAntidiagonalTuple
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_84.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseSmul
import Definitions.hex_84.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseVan
import Definitions.hex_ac.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Column
import Definitions.hex_e6.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_UInjOfColumn
import Definitions.hex_24.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseOpSmul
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
namespace PoleLengthBounds
end PoleLengthBounds


