-- Prove2me | Definitions.hex_29.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralDefiniteSourceConvergesContinuousIn
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralDefiniteSourceConvergesContinuousIn
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:50:13.065636+00:00
-- url     : https://prove2.me/theorems/2998f733-26e9-50d0-9605-3a1f7d01a3f9
-- title:
--   Theta Integral Definite Source Converges Continuous In
-- statement:
--   Definitions and structural lemmas for Theta Integral Definite Source Converges Continuous In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaIntegralDefiniteSourceConvergesContinuousIn.lean

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_ba.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteThetaIntegralIntegrableContinuous
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
namespace GlobalTheory.DefSourceInt
end GlobalTheory.DefSourceInt


