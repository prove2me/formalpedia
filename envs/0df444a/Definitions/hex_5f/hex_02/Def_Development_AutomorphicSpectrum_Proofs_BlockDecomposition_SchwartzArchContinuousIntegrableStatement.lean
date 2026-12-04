-- Prove2me | Definitions.hex_5f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzArchContinuousIntegrableStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzArchContinuousIntegrableStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:04:22.364537+00:00
-- url     : https://prove2.me/theorems/5f0235dc-95fa-58e9-a10a-1e79ad01337f
-- title:
--   Schwartz Arch Continuous Integrable Statement
-- statement:
--   Definitions and structural lemmas for Schwartz Arch Continuous Integrable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzArchContinuousIntegrableStatement.lean

import Mathlib
import Definitions.hex_5d.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzArchContinuousIntegrable
import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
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


