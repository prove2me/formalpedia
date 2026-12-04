-- Prove2me | Definitions.hex_24.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTracePairingEqInnerPsiStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTracePairingEqInnerPsiStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:47:54.411348+00:00
-- url     : https://prove2.me/theorems/2441acf4-f48d-57ea-99d5-5557dca885f7
-- title:
--   Character Trace Pairing Eq Inner Psi Statement
-- statement:
--   Definitions and structural lemmas for Character Trace Pairing Eq Inner Psi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterTracePairingEqInnerPsiStatement.lean

import Mathlib
import Definitions.hex_13.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTracePairingEqInnerPsi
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


