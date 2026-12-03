-- Prove2me | Definitions.hex_e8.hex_28.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PCorrOpEq
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PCorrOpEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T01:25:19.106088+00:00
-- url     : https://prove2.me/theorems/e828604f-a6c7-5d99-aa66-4cdc6f90e484
-- title:
--   PCorr Op Eq
-- statement:
--   Definitions and structural lemmas for PCorr Op Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PCorrOpEq.lean

import Definitions.hex_82.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_CorrOpEq
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Definitions.hex_ec.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_SpecCorrOfHolds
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


