-- Prove2me | Definitions.hex_a8.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PHensSplit
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PHensSplit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T01:25:26.695803+00:00
-- url     : https://prove2.me/theorems/a82b2e40-e84f-51b6-9285-2c27dc7e7d64
-- title:
--   PHens Split
-- statement:
--   Definitions and structural lemmas for PHens Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PHensSplit.lean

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


