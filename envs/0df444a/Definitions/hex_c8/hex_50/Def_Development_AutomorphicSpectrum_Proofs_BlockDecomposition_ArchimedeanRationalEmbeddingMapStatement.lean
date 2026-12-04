-- Prove2me | Definitions.hex_c8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRationalEmbeddingMapStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRationalEmbeddingMapStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T19:23:23.293631+00:00
-- url     : https://prove2.me/theorems/c850b2e2-87da-5886-a8f9-ae2fbe4a67ad
-- title:
--   Archimedean Rational Embedding Map Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Rational Embedding Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanRationalEmbeddingMapStatement.lean

import Mathlib
import Definitions.hex_e3.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRationalEmbeddingMap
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


