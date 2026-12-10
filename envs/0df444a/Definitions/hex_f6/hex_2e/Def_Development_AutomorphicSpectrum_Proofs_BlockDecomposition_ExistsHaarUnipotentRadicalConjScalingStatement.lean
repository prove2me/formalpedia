-- Prove2me | Definitions.hex_f6.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHaarUnipotentRadicalConjScalingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHaarUnipotentRadicalConjScalingStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T14:51:17.553466+00:00
-- url     : https://prove2.me/theorems/f62e88ee-e9f8-56c8-a898-f7b02a50a088
-- title:
--   Exists Haar Unipotent Radical Conj Scaling Statement
-- statement:
--   Definitions and structural lemmas for Exists Haar Unipotent Radical Conj Scaling Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsHaarUnipotentRadicalConjScalingStatement.lean

import Mathlib
import Definitions.hex_30.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHaarUnipotentRadicalConjScaling
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.CompanionTheory.QKAvg
attribute [local instance] Formalism.BasicNotions.Host.cmStar


