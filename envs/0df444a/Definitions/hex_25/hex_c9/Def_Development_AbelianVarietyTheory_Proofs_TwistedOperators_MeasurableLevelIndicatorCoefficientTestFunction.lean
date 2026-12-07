-- Prove2me | Definitions.hex_25.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurableLevelIndicatorCoefficientTestFunction
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurableLevelIndicatorCoefficientTestFunction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T21:08:24.445516+00:00
-- url     : https://prove2.me/theorems/25c91cbd-4681-50eb-a29d-4ec600e05a24
-- title:
--   Measurable Level Indicator Coefficient Test Function
-- statement:
--   Definitions and structural lemmas for Measurable Level Indicator Coefficient Test Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasurableLevelIndicatorCoefficientTestFunction.lean

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_66.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRealPlacesMatrixCoefficientProduct
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SepPer.CoefMeas
end GlobalTheory.SepPer.CoefMeas


