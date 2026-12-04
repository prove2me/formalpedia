-- Prove2me | Definitions.hex_51.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianSplitRankOneStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianSplitRankOneStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:34:20.813551+00:00
-- url     : https://prove2.me/theorems/512e1bf4-3464-5902-a7ef-708ed0b6787e
-- title:
--   Hermitian Split Rank One Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Split Rank One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianSplitRankOneStatement.lean

import Mathlib
import Definitions.hex_e1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianSplitRankOne
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal


