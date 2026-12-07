-- Prove2me | Definitions.hex_f1.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothnessStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothnessStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:00.968483+00:00
-- url     : https://prove2.me/theorems/f1fbca1d-7e8f-5fb9-935d-bb726bc147c2
-- title:
--   Whittaker Smoothness Statement
-- statement:
--   Definitions and structural lemmas for Whittaker Smoothness Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSmoothnessStatement.lean

import Mathlib
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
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


