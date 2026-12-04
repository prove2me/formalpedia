-- Prove2me | Definitions.hex_19.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceVanishes
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceVanishes
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:56:22.042214+00:00
-- url     : https://prove2.me/theorems/198151a4-5827-517f-b62e-dc3463849b29
-- title:
--   Pseudocoefficient Trace Vanishes
-- statement:
--   Definitions and structural lemmas for Pseudocoefficient Trace Vanishes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PseudocoefficientTraceVanishes.lean

import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open GlobalTheory.HCChar GlobalTheory.Orb GlobalTheory.FlagLeviGroup
namespace GlobalTheory.IndTraceZero
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : GlobalTheory.RealInd.Flag n a}
end GlobalTheory.IndTraceZero
namespace GlobalTheory.IndTraceZero
open GlobalTheory.HCChar GlobalTheory.Published
end GlobalTheory.IndTraceZero


