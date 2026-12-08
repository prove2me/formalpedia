-- Prove2me | Definitions.hex_a2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSeriesSmoothModerateGrowthDeriv
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSeriesSmoothModerateGrowthDeriv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T01:38:53.36306+00:00
-- url     : https://prove2.me/theorems/a2583f05-f4fa-5cc2-b47d-4bde2a1c41d0
-- title:
--   Poincare Series Smooth Moderate Growth Deriv
-- statement:
--   Definitions and structural lemmas for Poincare Series Smooth Moderate Growth Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PoincareSeriesSmoothModerateGrowthDeriv.lean

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientPoincareSeriesIsAutomorphicStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_a5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonLevelGrowthExponentGKMap
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_0a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevelIndicatorCoefficientTestLeDecayStatement
import Definitions.hex_62.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientPoincareSeriesSummableMajorantStatement
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtLevelIndicatorCoefficientTestOneParamStatement
import Definitions.hex_77.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DecayWeightOneParamTranslateLeConstMulStatement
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
noncomputable section
namespace GlobalTheory.PoinDer
variable {D : D7}
end GlobalTheory.PoinDer
end


