-- Prove2me | Definitions.hex_7f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevelIndicatorCoefficientTestLeDecay
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevelIndicatorCoefficientTestLeDecay
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T20:58:05.593931+00:00
-- url     : https://prove2.me/theorems/7fd3d10a-8a26-591b-9457-5b5eaf50fb62
-- title:
--   Norm Level Indicator Coefficient Test Le Decay
-- statement:
--   Definitions and structural lemmas for Norm Level Indicator Coefficient Test Le Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormLevelIndicatorCoefficientTestLeDecay.lean

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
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
open Classical
namespace GlobalTheory.PoinTerm
end GlobalTheory.PoinTerm


