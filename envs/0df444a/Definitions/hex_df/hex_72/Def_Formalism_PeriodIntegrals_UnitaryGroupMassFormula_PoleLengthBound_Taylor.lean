-- Prove2me | Definitions.hex_df.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Taylor
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Taylor
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:09:34.095063+00:00
-- url     : https://prove2.me/theorems/df7283e8-7e59-58c6-80df-ac08d9ef5035
-- title:
--   Taylor
-- statement:
--   Definitions and structural lemmas for Taylor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/Taylor.lean

import Definitions.hex_ad.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_AssembleAlt
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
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


