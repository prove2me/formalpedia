-- Prove2me | Definitions.hex_22.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralSubst
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralSubst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:17:06.804075+00:00
-- url     : https://prove2.me/theorems/22eb736d-6b99-5c53-a604-2741cc64f431
-- title:
--   Integral Subst
-- statement:
--   Definitions and structural lemmas for Integral Subst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralSubst.lean

import Mathlib
import Definitions.hex_4b.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_VandermondeConjugatePrimes
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.IndefiniteRowSideFullHecke.VandermondeConjugatePrimes
namespace GlobalTheory.CurveToStdLog
open MvPowerSeries
variable {l : ℕ} [Fact l.Prime] {κ κ' : Type}
end GlobalTheory.CurveToStdLog


