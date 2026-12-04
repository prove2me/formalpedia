-- Prove2me | Definitions.hex_36.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParame
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParame
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:36:09.248305+00:00
-- url     : https://prove2.me/theorems/36a62d04-2710-56f9-a584-8d32dbc3efdf
-- title:
--   Is Real Theta Parameter Pair Theta Partner Signed Parame
-- statement:
--   Definitions and structural lemmas for Is Real Theta Parameter Pair Theta Partner Signed Parame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsRealThetaParameterPairThetaPartnerSignedParame.lean

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.PairLift.FromSigned
end GlobalTheory.PairLift.FromSigned
namespace GlobalTheory.PairLift.FromSigned
def lst (P : SPar) (c : ℚ) (s : Bool) (p : ℚ → Prop) [DecidablePred p] : List ℚ :=
  GlobalTheory.SignedHC.descList ((P.filter fun x => x.2 = s ∧ p (x.1 - c)).image fun x => x.1 - c)
end GlobalTheory.PairLift.FromSigned
namespace GlobalTheory.PairLift.FromSigned
end GlobalTheory.PairLift.FromSigned


