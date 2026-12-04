-- Prove2me | Definitions.hex_3e.hex_45.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PBcGood
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PBcGood
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:43:00.796902+00:00
-- url     : https://prove2.me/theorems/3e455f4a-a867-54d9-94c0-3589876376d0
-- title:
--   PBc Good
-- statement:
--   Definitions and structural lemmas for PBc Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PBcGood.lean

import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh TensorProduct UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (FEt Cover gen piece IsHEig)
universe u v


