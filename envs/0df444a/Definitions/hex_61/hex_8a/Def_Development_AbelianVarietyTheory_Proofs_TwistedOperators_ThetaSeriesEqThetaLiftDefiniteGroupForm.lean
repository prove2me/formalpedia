-- Prove2me | Definitions.hex_61.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesEqThetaLiftDefiniteGroupForm
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesEqThetaLiftDefiniteGroupForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:16:57.647409+00:00
-- url     : https://prove2.me/theorems/618ad680-15cf-5d93-bd20-14928efa905d
-- title:
--   Theta Series Eq Theta Lift Definite Group Form
-- statement:
--   Definitions and structural lemmas for Theta Series Eq Theta Lift Definite Group Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaSeriesEqThetaLiftDefiniteGroupForm.lean

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesFourth
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TraceLift
end GlobalTheory.TraceLift


