-- Prove2me | Definitions.hex_3e.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PValLiftB
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PValLiftB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:50.647541+00:00
-- url     : https://prove2.me/theorems/3eae218c-f8a9-56e5-a890-aaff3bf15cd7
-- title:
--   PVal Lift B
-- statement:
--   Definitions and structural lemmas for PVal Lift B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PValLiftB.lean

import Definitions.hex_f6.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_ResClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory.Gal.TranscendenceTraces (gp pt)
open UpperTheory.Gal.crystallineComparison (resPt)
open UpperTheory.Gal UpperTheory.Gal.Mod


