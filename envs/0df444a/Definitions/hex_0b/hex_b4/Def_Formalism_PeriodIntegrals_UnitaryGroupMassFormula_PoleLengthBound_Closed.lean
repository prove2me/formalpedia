-- Prove2me | Definitions.hex_0b.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Closed
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Closed
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:36:05.963931+00:00
-- url     : https://prove2.me/theorems/0bb4fe70-e676-57c6-9d0c-37076b416a28
-- title:
--   Closed
-- statement:
--   Definitions and structural lemmas for Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/Closed.lean

import Definitions.hex_e7.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_ColDeriv
import Definitions.hex_ec.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_UnitCols
import Definitions.hex_d4.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorHasse
import Definitions.hex_ac.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Column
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
end PI.PoleLengthCount


