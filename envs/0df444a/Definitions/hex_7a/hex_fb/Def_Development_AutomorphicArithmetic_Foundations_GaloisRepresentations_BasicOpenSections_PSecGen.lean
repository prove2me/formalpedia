-- Prove2me | Definitions.hex_7a.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSecGen
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSecGen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T01:25:35.608095+00:00
-- url     : https://prove2.me/theorems/7afb8b18-444b-5633-99b4-b62d846acca2
-- title:
--   PSec Gen
-- statement:
--   Definitions and structural lemmas for PSec Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PSecGen.lean

import Definitions.hex_f6.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_ResClosed
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open UpperTheory.Gal.TranscendenceTraces (gp pt Wt fib IsWt nwt LocNml)
open UpperTheory.Gal.crystallineComparison (resPt twist PtId)
open UpperTheory.Gal UpperTheory.Gal.Mod


