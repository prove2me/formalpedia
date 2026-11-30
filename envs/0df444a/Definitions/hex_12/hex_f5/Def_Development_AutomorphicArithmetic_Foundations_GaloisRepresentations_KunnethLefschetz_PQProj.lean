-- Prove2me | Definitions.hex_12.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PQProj
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PQProj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:33:08.770491+00:00
-- url     : https://prove2.me/theorems/12f5dd41-8e18-55dd-adf4-58ed63c37c92
-- title:
--   PQProj
-- statement:
--   Definitions and structural lemmas for PQProj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/PQProj.lean

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace
open scoped TensorProduct
namespace UpperTheory.Gal.KunnethLefschetz
end UpperTheory.Gal.KunnethLefschetz


