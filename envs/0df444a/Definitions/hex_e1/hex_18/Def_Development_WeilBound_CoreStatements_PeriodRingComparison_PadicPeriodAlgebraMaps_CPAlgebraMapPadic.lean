-- Prove2me | Definitions.hex_e1.hex_18.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_PadicPeriodAlgebraMaps_CPAlgebraMapPadic
-- name    : Development_WeilBound_CoreStatements_PeriodRingComparison_PadicPeriodAlgebraMaps_CPAlgebraMapPadic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:28.394935+00:00
-- url     : https://prove2.me/theorems/e1185358-3616-5b58-ae0d-1f8d4e37fb1e
-- title:
--   CPAlgebra Map Padic
-- statement:
--   Definitions and structural lemmas for CPAlgebra Map Padic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/PadicPeriodAlgebraMaps/CPAlgebraMapPadic.lean

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
namespace Cmp6
variable (l : ℕ) [Fact l.Prime]
def cP : Reformulated.AutPerF.BdRPlus l (OC l) ≃+* Formalism.Per6.BdRp l :=
  Reformulated.AutPerF.BdRPlus.mapEquiv l (e l)
end Cmp6


