-- Prove2me | Definitions.hex_62.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_Combine
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_Combine
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:49:03.525077+00:00
-- url     : https://prove2.me/theorems/62db4c9d-d5f7-532a-b200-16f0a873a3cf
-- title:
--   Combine
-- statement:
--   Definitions and structural lemmas for Combine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/Combine.lean

import Definitions.hex_ac.hex_70.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Cong MvPolynomial
namespace UpperTheory.Gal.Gen
variable {k : Type} [NormedField k] [IsUltrametricDist k] {J : Type}
end UpperTheory.Gal.Gen
end


