-- Prove2me | Definitions.hex_42.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixMapBaseChangeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixMapBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:03:02.941054+00:00
-- url     : https://prove2.me/theorems/42c74b5a-2dc6-5d15-bb3d-32d40a188b9b
-- title:
--   Levi Matrix Map Base Change Statement
-- statement:
--   Definitions and structural lemmas for Levi Matrix Map Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviMatrixMapBaseChangeStatement.lean

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixMapBaseChange
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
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
open scoped TensorProduct


