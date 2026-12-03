-- Prove2me | Definitions.hex_02.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PFinCov
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PFinCov
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T01:25:09.106489+00:00
-- url     : https://prove2.me/theorems/02cf8124-a545-5e88-bfaf-e2284009191b
-- title:
--   PFin Cov
-- statement:
--   Definitions and structural lemmas for PFin Cov, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/PFinCov.lean

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_32.hex_3b.Def_Development_EtaleCohomology_EtaleTrace_FinLCover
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


