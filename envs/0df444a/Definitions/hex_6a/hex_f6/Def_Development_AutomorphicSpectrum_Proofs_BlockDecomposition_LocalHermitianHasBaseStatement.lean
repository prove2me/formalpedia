-- Prove2me | Definitions.hex_6a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianHasBaseStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianHasBaseStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:57:51.888908+00:00
-- url     : https://prove2.me/theorems/6af638d4-650d-5c19-84b0-bc1ce8e75c31
-- title:
--   Local Hermitian Has Base Statement
-- statement:
--   Definitions and structural lemmas for Local Hermitian Has Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHermitianHasBaseStatement.lean

import Mathlib
import Definitions.hex_df.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianHasBase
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


