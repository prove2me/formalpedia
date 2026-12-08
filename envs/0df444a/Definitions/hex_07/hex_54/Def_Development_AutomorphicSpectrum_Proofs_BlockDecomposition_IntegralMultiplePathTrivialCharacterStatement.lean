-- Prove2me | Definitions.hex_07.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMultiplePathTrivialCharacterStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMultiplePathTrivialCharacterStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T02:40:14.390018+00:00
-- url     : https://prove2.me/theorems/075436d1-7f14-584b-b5bb-91a124f33d0e
-- title:
--   Integral Multiple Path Trivial Character Statement
-- statement:
--   Definitions and structural lemmas for Integral Multiple Path Trivial Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralMultiplePathTrivialCharacterStatement.lean

import Mathlib
import Definitions.hex_4a.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMultiplePathTrivialCharacter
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


