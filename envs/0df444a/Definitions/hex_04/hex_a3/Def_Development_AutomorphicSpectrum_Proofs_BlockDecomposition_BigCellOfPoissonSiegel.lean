-- Prove2me | Definitions.hex_04.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellOfPoissonSiegel
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellOfPoissonSiegel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:15:55.316293+00:00
-- url     : https://prove2.me/theorems/04a3fd30-0038-5148-bb2f-e0942251d48c
-- title:
--   Big Cell Of Poisson Siegel
-- statement:
--   Definitions and structural lemmas for Big Cell Of Poisson Siegel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BigCellOfPoissonSiegel.lean

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.WeilSiegel
end GlobalTheory.CompanionTheory.WeilSiegel


