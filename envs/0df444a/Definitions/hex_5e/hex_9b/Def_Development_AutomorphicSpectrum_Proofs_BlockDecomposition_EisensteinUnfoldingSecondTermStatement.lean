-- Prove2me | Definitions.hex_5e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinUnfoldingSecondTermStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinUnfoldingSecondTermStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T06:01:48.387007+00:00
-- url     : https://prove2.me/theorems/5e9b11fe-524c-50ea-9dbb-8972810e8c03
-- title:
--   Eisenstein Unfolding Second Term Statement
-- statement:
--   Definitions and structural lemmas for Eisenstein Unfolding Second Term Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinUnfoldingSecondTermStatement.lean

import Mathlib
import Definitions.hex_f4.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinUnfoldingSecondTerm
import Definitions.hex_f2.hex_cd.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_Unfold2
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


