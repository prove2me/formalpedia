-- Prove2me | Definitions.hex_35.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittFrameStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittFrameStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T12:32:51.685958+00:00
-- url     : https://prove2.me/theorems/35596e91-dac7-56ee-8c4f-720214bdc3fb
-- title:
--   Local Witt Frame Statement
-- statement:
--   Definitions and structural lemmas for Local Witt Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalWittFrameStatement.lean

import Mathlib
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittFrame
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


