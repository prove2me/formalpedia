-- Prove2me | Definitions.hex_b7.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_KunLHolds
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_KunLHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:33:08.769205+00:00
-- url     : https://prove2.me/theorems/b7246d37-f646-5a80-9586-760e41291ac6
-- title:
--   Kun LHolds
-- statement:
--   Definitions and structural lemmas for Kun LHolds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/KunLHolds.lean

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum


