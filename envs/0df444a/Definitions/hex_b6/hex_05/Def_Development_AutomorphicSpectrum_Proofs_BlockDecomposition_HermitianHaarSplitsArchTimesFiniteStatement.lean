-- Prove2me | Definitions.hex_b6.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianHaarSplitsArchTimesFiniteStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianHaarSplitsArchTimesFiniteStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:48:11.669399+00:00
-- url     : https://prove2.me/theorems/b6054271-959f-5eb9-af22-0697da254f04
-- title:
--   Hermitian Haar Splits Arch Times Finite Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Haar Splits Arch Times Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianHaarSplitsArchTimesFiniteStatement.lean

import Mathlib
import Definitions.hex_c6.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianHaarSplitsArchTimesFinite
import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_d6.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermInf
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.SiegelND.Integ


