-- Prove2me | Definitions.hex_da.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_PGeoPB
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_PGeoPB
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T21:03:17.291407+00:00
-- url     : https://prove2.me/theorems/daf9e25f-81a8-5ebb-96d1-f627f8c12fa9
-- title:
--   PGeo PB
-- statement:
--   Definitions and structural lemmas for PGeo PB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/PGeoPB.lean

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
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
namespace UpperTheory.Gal.KunnethLefschetz.Di
section Sq
variable {C : Type*} [Category C] [HasPullbacks C]
end Sq
end UpperTheory.Gal.KunnethLefschetz.Di


