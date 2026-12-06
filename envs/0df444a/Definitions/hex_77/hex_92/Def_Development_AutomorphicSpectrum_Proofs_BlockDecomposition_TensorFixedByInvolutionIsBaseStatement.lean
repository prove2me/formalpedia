-- Prove2me | Definitions.hex_77.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFixedByInvolutionIsBaseStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFixedByInvolutionIsBaseStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:00:29.62499+00:00
-- url     : https://prove2.me/theorems/77923508-2d37-5901-9c92-e321f249ee73
-- title:
--   Tensor Fixed By Involution Is Base Statement
-- statement:
--   Definitions and structural lemmas for Tensor Fixed By Involution Is Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorFixedByInvolutionIsBaseStatement.lean

import Mathlib
import Definitions.hex_4f.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFixedByInvolutionIsBase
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


