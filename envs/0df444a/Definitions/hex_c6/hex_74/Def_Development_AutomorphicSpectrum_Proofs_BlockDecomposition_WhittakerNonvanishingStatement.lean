-- Prove2me | Definitions.hex_c6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:35.188788+00:00
-- url     : https://prove2.me/theorems/c674a79c-a678-5cf4-870b-31a74e7dbb20
-- title:
--   Whittaker Nonvanishing Statement
-- statement:
--   Definitions and structural lemmas for Whittaker Nonvanishing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishingStatement.lean

import Mathlib
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel


