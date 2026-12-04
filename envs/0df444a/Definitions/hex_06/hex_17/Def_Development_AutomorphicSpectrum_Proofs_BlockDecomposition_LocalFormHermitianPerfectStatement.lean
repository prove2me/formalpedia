-- Prove2me | Definitions.hex_06.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFormHermitianPerfectStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFormHermitianPerfectStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:35:18.016024+00:00
-- url     : https://prove2.me/theorems/0617be26-a43c-5138-8432-4c3231305a3b
-- title:
--   Local Form Hermitian Perfect Statement
-- statement:
--   Definitions and structural lemmas for Local Form Hermitian Perfect Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFormHermitianPerfectStatement.lean

import Mathlib
import Definitions.hex_68.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFormHermitianPerfect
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


