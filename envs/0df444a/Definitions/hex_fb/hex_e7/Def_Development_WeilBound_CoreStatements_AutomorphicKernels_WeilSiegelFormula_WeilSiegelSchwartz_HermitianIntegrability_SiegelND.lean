-- Prove2me | Definitions.hex_fb.hex_e7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_HermitianIntegrability_SiegelND
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_HermitianIntegrability_SiegelND
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T21:26:08.860836+00:00
-- url     : https://prove2.me/theorems/fbe7933c-7df3-5cf4-915f-3ee4c8de1d8b
-- title:
--   Siegel ND
-- statement:
--   Definitions and structural lemmas for Siegel ND, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/WeilSiegelFormula/WeilSiegelSchwartz/HermitianIntegrability/SiegelND.lean

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_HermitianIntegrability_PureIdentity
import Definitions.hex_22.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_HermitianIntegrability_HermitianIntegration
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_64.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqThetaPartNondegenerateStatement
import Definitions.hex_61.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasuresStatement
import Definitions.hex_89.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionSchwartzBruhatStatement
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
namespace PositivityTheory.PfWsf.Hand.Merge
end PositivityTheory.PfWsf.Hand.Merge


