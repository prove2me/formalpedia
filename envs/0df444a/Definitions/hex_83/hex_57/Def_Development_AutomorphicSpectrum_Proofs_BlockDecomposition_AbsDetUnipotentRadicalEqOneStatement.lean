-- Prove2me | Definitions.hex_83.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsDetUnipotentRadicalEqOneStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsDetUnipotentRadicalEqOneStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T02:23:47.292654+00:00
-- url     : https://prove2.me/theorems/83579ded-2c41-5f8a-b3aa-820df2697d30
-- title:
--   Abs Det Unipotent Radical Eq One Statement
-- statement:
--   Definitions and structural lemmas for Abs Det Unipotent Radical Eq One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsDetUnipotentRadicalEqOneStatement.lean

import Mathlib
import Definitions.hex_dd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsDetUnipotentRadicalEqOne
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


