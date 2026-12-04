-- Prove2me | Definitions.hex_a6.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusArchimedeanFrameConjugationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusArchimedeanFrameConjugationStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T19:17:20.745559+00:00
-- url     : https://prove2.me/theorems/a6971ed9-ba7d-5185-8713-f77f5f2f5473
-- title:
--   Torus Archimedean Frame Conjugation Statement
-- statement:
--   Definitions and structural lemmas for Torus Archimedean Frame Conjugation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusArchimedeanFrameConjugationStatement.lean

import Mathlib
import Definitions.hex_78.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusArchimedeanFrameConjugation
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


