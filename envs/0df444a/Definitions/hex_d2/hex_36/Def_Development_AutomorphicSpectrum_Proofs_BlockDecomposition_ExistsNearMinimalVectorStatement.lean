-- Prove2me | Definitions.hex_d2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNearMinimalVectorStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNearMinimalVectorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:56.707925+00:00
-- url     : https://prove2.me/theorems/d23679dd-20e2-5399-91b3-6f079b4c9316
-- title:
--   Exists Near Minimal Vector Statement
-- statement:
--   Definitions and structural lemmas for Exists Near Minimal Vector Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsNearMinimalVectorStatement.lean

import Mathlib
import Definitions.hex_4d.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNearMinimalVector
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal


