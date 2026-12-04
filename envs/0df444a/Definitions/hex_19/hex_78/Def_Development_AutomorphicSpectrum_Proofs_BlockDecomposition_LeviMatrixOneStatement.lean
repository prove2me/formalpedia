-- Prove2me | Definitions.hex_19.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixOneStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixOneStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:03:44.076642+00:00
-- url     : https://prove2.me/theorems/19786696-40c3-5e87-8844-ca0a57fcbb36
-- title:
--   Levi Matrix One Statement
-- statement:
--   Definitions and structural lemmas for Levi Matrix One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviMatrixOneStatement.lean

import Mathlib
import Definitions.hex_b5.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixOne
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


