-- Prove2me | Definitions.hex_26.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinThetaInvariance
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinThetaInvariance
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T05:48:04.725178+00:00
-- url     : https://prove2.me/theorems/26a63b1f-9036-5856-b5d9-9a475f42a316
-- title:
--   Eisenstein Theta Invariance
-- statement:
--   Definitions and structural lemmas for Eisenstein Theta Invariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinThetaInvariance.lean

import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_28.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantLeviElementStatement
import Definitions.hex_2b.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslateStatement
import Definitions.hex_9b.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantWeylInvolutionStatement
import Definitions.hex_89.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalGroupLeOfGeneratorsMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.EisCellsTheta
end GlobalTheory.CompanionTheory.EisCellsTheta


