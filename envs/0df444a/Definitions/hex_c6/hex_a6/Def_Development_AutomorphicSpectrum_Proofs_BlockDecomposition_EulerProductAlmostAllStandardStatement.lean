-- Prove2me | Definitions.hex_c6.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductAlmostAllStandardStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductAlmostAllStandardStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:51:28.731724+00:00
-- url     : https://prove2.me/theorems/c6a65f68-fb69-5e6e-96d2-8bb54eae81ab
-- title:
--   Euler Product Almost All Standard Statement
-- statement:
--   Definitions and structural lemmas for Euler Product Almost All Standard Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerProductAlmostAllStandardStatement.lean

import Mathlib
import Definitions.hex_4e.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductAlmostAllStandard
import Mathlib
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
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


