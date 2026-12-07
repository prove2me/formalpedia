-- Prove2me | Definitions.hex_04.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntriesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntriesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:48:59.42966+00:00
-- url     : https://prove2.me/theorems/04abe15a-e0cf-5ccf-bccb-96069f4d28b4
-- title:
--   Whittaker Support Compact Bounded Entries Statement
-- statement:
--   Definitions and structural lemmas for Whittaker Support Compact Bounded Entries Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportCompactBoundedEntriesStatement.lean

import Mathlib
import Definitions.hex_47.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntries
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel


