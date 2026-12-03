-- Prove2me | Definitions.hex_71.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PWtVal
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PWtVal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T01:25:38.076532+00:00
-- url     : https://prove2.me/theorems/715b53ac-451b-531b-a8e4-8c85aaa90f26
-- title:
--   PWt Val
-- statement:
--   Definitions and structural lemmas for PWt Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PWtVal.lean

import Mathlib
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory.Gal.TranscendenceTraces (gp pt Wt fib IsWt)
open UpperTheory.Gal.crystallineComparison (resPt)
namespace UpperTheory.Gal.Mod
end UpperTheory.Gal.Mod
end


