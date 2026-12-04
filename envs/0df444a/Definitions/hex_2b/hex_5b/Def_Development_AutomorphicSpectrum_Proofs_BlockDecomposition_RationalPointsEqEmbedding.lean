-- Prove2me | Definitions.hex_2b.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalPointsEqEmbedding
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalPointsEqEmbedding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T18:49:09.944+00:00
-- url     : https://prove2.me/theorems/2b5bf4d1-d4da-4150-b15b-fbe12c6311d5
-- title:
--   Rational Points Eq Embedding
-- statement:
--   Definitions and structural lemmas for Rational Points Eq Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalPointsEqEmbedding.lean

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.CompanionTheory.CFin
end GlobalTheory.CompanionTheory.CFin


