-- Prove2me | Definitions.hex_f1.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPowerIntegrableWeylOrbit
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPowerIntegrableWeylOrbit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T15:13:45.169477+00:00
-- url     : https://prove2.me/theorems/f16d0f54-e4c0-53c5-8dac-30c020b1790e
-- title:
--   Height Power Integrable Weyl Orbit
-- statement:
--   Definitions and structural lemmas for Height Power Integrable Weyl Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightPowerIntegrableWeylOrbit.lean

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_2d.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightRightTranslateCompactBound
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_16.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFirstBlockGroupEmbeddingStatement
import Definitions.hex_42.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPullbackFirstBlockStatement
import Definitions.hex_90.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPowerSummableRationalHermitianStatement
import Definitions.hex_4d.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfSummableFundamentalDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.HermConv
end GlobalTheory.CompanionTheory.HermConv
end


