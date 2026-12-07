-- Prove2me | Definitions.hex_97.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMultiplierTemperateStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMultiplierTemperateStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T22:17:23.754127+00:00
-- url     : https://prove2.me/theorems/97bd1268-bf95-5409-ae3c-6607547df777
-- title:
--   Archimedean Multiplier Temperate Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Multiplier Temperate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanMultiplierTemperateStatement.lean

import Mathlib
import Definitions.hex_20.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMultiplierTemperate
import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRs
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.CompanionTheory.WSum
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


