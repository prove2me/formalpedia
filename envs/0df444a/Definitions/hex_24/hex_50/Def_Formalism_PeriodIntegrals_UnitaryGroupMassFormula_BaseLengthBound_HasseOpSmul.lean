-- Prove2me | Definitions.hex_24.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseOpSmul
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseOpSmul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:07.514057+00:00
-- url     : https://prove2.me/theorems/245021a3-6189-5384-a2d3-3764f5a3767e
-- title:
--   Hasse Op Smul
-- statement:
--   Definitions and structural lemmas for Hasse Op Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/HasseOpSmul.lean

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j}
  {la : HeightOneSpectrum (𝓞 B.KO)} {N : ℕ} {w : Fin N → B.Cusp j wL}
end PoleLengthBounds


