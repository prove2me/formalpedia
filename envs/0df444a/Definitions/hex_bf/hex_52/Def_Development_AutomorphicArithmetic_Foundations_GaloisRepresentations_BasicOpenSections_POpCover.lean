-- Prove2me | Definitions.hex_bf.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_POpCover
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_POpCover
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T06:46:21.25696+00:00
-- url     : https://prove2.me/theorems/bf52ee29-9b06-554b-a969-fb3b10765d84
-- title:
--   POp Cover
-- statement:
--   Definitions and structural lemmas for POp Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/POpCover.lean

import Definitions.hex_c0.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_OpCover
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Definitions.hex_58.hex_47.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_BTrPushQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et GlobalTheory.GalV
open UpperTheory.Gal.TranscendenceTraces (gp pt Wt fib IsWt)
open UpperTheory.Gal.crystallineComparison (PtId fn)
open UpperTheory.Gal UpperTheory.Gal.Mod


