-- Prove2me | Definitions.hex_b9.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_FiltOk
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_FiltOk
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:07:30.239263+00:00
-- url     : https://prove2.me/theorems/b9953deb-2da0-54ee-b6bb-557a37064505
-- title:
--   Filt Ok
-- statement:
--   Definitions and structural lemmas for Filt Ok, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/FiltOk.lean

import Definitions.hex_33.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_GradedCoef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
namespace PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
end PI.PoleLengthCount


