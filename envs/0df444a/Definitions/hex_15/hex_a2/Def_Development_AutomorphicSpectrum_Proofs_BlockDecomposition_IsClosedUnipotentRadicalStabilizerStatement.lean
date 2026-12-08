-- Prove2me | Definitions.hex_15.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedUnipotentRadicalStabilizerStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedUnipotentRadicalStabilizerStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T02:21:51.485715+00:00
-- url     : https://prove2.me/theorems/15a2588e-b263-52bc-a5a5-33a63b5600da
-- title:
--   Is Closed Unipotent Radical Stabilizer Statement
-- statement:
--   Definitions and structural lemmas for Is Closed Unipotent Radical Stabilizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedUnipotentRadicalStabilizerStatement.lean

import Mathlib
import Definitions.hex_55.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedUnipotentRadicalStabilizer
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


