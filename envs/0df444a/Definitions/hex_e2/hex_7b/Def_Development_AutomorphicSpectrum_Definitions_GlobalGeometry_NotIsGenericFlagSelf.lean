-- Prove2me | Definitions.hex_e2.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsGenericFlagSelf
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsGenericFlagSelf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:02:19.948812+00:00
-- url     : https://prove2.me/theorems/e27b652c-ce18-4d21-a622-a3cc2a11ade9
-- title:
--   Not Is Generic Flag Self
-- statement:
--   Definitions and structural lemmas for Not Is Generic Flag Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsGenericFlagSelf.lean

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.FlagModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
def jPlane (Ω : Type) [Field Ω] : (Fin 2 → Ω) →+ (Fin 2 → RatFunc Ω) :=
  ((algebraMap Ω (RatFunc Ω)).toAddMonoidHom).compLeft (Fin 2)
end GlobalTheory.CompanionTheory.Ar.FlagModel


