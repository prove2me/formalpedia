-- Prove2me | Definitions.hex_2e.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBaseStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBaseStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:35:03.312845+00:00
-- url     : https://prove2.me/theorems/2e14262d-dad6-5516-9c1a-8425efe2c130
-- title:
--   Flag Transitive Of Base Statement
-- statement:
--   Definitions and structural lemmas for Flag Transitive Of Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagTransitiveOfBaseStatement.lean

import Mathlib
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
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


