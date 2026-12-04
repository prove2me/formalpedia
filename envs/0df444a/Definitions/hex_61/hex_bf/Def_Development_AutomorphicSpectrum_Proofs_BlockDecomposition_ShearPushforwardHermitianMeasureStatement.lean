-- Prove2me | Definitions.hex_61.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPushforwardHermitianMeasureStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPushforwardHermitianMeasureStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:10:59.798482+00:00
-- url     : https://prove2.me/theorems/61bf62be-62db-57c6-bb84-b1952ab77be6
-- title:
--   Shear Pushforward Hermitian Measure Statement
-- statement:
--   Definitions and structural lemmas for Shear Pushforward Hermitian Measure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShearPushforwardHermitianMeasureStatement.lean

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPushforwardHermitianMeasure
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


