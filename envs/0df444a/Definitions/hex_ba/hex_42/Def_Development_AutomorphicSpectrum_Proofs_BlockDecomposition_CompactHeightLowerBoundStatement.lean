-- Prove2me | Definitions.hex_ba.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactHeightLowerBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactHeightLowerBoundStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:21.139841+00:00
-- url     : https://prove2.me/theorems/ba42f854-c90c-5794-a0e9-9aafb3364e08
-- title:
--   Compact Height Lower Bound Statement
-- statement:
--   Definitions and structural lemmas for Compact Height Lower Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactHeightLowerBoundStatement.lean

import Mathlib
import Definitions.hex_a6.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactHeightLowerBound
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal


