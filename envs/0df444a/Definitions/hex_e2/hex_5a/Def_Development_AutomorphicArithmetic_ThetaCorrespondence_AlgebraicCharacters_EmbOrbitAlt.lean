-- Prove2me | Definitions.hex_e2.hex_5a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbitAlt
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbitAlt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T20:19:40.549482+00:00
-- url     : https://prove2.me/theorems/e25a3236-5337-54ed-903c-83b632257360
-- title:
--   Emb Orbit Alt
-- statement:
--   Definitions and structural lemmas for Emb Orbit Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/AlgebraicCharacters/EmbOrbitAlt.lean

import Definitions.hex_34.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbit
import Definitions.hex_4c.hex_84.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ComplDefY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Lit.CharWD GlobalTheory.Published
section SlopeTestRemainingChoices
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual UpperTheory.V.W
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] {w : Plc F}
end SlopeTestRemainingChoices


