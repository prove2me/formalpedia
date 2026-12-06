-- Prove2me | Definitions.hex_1d.hex_26.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_ThetaKernelDeRham_KerThetaEqSpanSymmTBdR
-- name    : Development_WeilBound_CoreStatements_PeriodRingComparison_ThetaKernelDeRham_KerThetaEqSpanSymmTBdR
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:55:43.93492+00:00
-- url     : https://prove2.me/theorems/1d2694e5-b741-5893-9ded-09d79efe8ab1
-- title:
--   Ker Theta Eq Span Symm TBd R
-- statement:
--   Definitions and structural lemmas for Ker Theta Eq Span Symm TBd R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/ThetaKernelDeRham/KerThetaEqSpanSymmTBdR.lean

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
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
def cPd : Reformulated.AutPerF.BdRPlus l (OC l) ≃+* Formalism.Per6.BdRp l := Reformulated.AutPerF.BdRPlus.mapEquiv l (e l)
def cD : Reformulated.AutPerF.BdR l (OC l) ≃+* Formalism.Per6.BdR l :=
  IsFractionRing.ringEquivOfRingEquiv (cPd l)
end Cmp6


