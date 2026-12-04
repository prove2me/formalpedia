-- Prove2me | Definitions.hex_59.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMeasureScalingByUnitsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMeasureScalingByUnitsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:10:39.119234+00:00
-- url     : https://prove2.me/theorems/593fdfcb-f603-5c48-8a58-0bb20f34cb31
-- title:
--   Archimedean Measure Scaling By Units Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Measure Scaling By Units Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanMeasureScalingByUnitsStatement.lean

import Mathlib
import Definitions.hex_b1.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMeasureScalingByUnits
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


