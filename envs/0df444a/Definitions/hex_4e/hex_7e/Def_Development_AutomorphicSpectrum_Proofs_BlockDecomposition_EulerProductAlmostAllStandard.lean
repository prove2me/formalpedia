-- Prove2me | Definitions.hex_4e.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductAlmostAllStandard
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductAlmostAllStandard
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:41:10.345178+00:00
-- url     : https://prove2.me/theorems/4e7ef919-d5a8-5bc2-9f25-444cbb794535
-- title:
--   Euler Product Almost All Standard
-- statement:
--   Definitions and structural lemmas for Euler Product Almost All Standard, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerProductAlmostAllStandard.lean

import Mathlib
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_f7.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasurableProjInf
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.WhitFree.Euler
end GlobalTheory.CompanionTheory.WhitFree.Euler


