-- Prove2me | Definitions.hex_85.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilConvergentRange
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilConvergentRange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:08:02.391569+00:00
-- url     : https://prove2.me/theorems/85d773d6-3e51-5cea-8b40-44de5f9fb707
-- title:
--   Siegel Weil Convergent Range
-- statement:
--   Definitions and structural lemmas for Siegel Weil Convergent Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilConvergentRange.lean

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_d6.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermInf
import Definitions.hex_71.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSiegelWeilIntegralIdentityStatement
import Definitions.hex_9b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAdelicSiegelWeilIntegralIdentityStatement
import Definitions.hex_ee.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicHaarSplitsAsArchTimesFiniteStatement
import Definitions.hex_b6.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianHaarSplitsArchTimesFiniteStatement
import Definitions.hex_24.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTracePairingEqInnerPsiStatement
import Definitions.hex_35.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSchwartzFunctionIntegrableStatement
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
namespace GlobalTheory.CompanionTheory.SiegelND.Integ
end GlobalTheory.CompanionTheory.SiegelND.Integ


