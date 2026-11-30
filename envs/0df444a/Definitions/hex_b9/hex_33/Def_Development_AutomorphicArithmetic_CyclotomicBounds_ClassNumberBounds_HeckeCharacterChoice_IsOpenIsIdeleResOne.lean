-- Prove2me | Definitions.hex_b9.hex_33.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_IsOpenIsIdeleResOne
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_IsOpenIsIdeleResOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:34:53.991265+00:00
-- url     : https://prove2.me/theorems/b933f585-a97d-5c98-9023-0f0604e7ea68
-- title:
--   Is Open Is Idele Res One
-- statement:
--   Definitions and structural lemmas for Is Open Is Idele Res One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/HeckeCharacterChoice/IsOpenIsIdeleResOne.lean

import Definitions.hex_49.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_PrincipalIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
namespace KStar.Choice
open KStar.IdealValuations
variable {E : Type*} [Field E] [NumberField E] {𝔪 : Ideal (𝓞 E)}
noncomputable def resExp (𝔪 : Ideal (𝓞 E)) (v : HeightOneSpectrum (𝓞 E)) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk 𝔪).factors
end KStar.Choice


