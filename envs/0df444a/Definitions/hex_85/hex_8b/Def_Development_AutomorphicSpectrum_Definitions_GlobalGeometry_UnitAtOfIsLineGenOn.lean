-- Prove2me | Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:06:25.970805+00:00
-- url     : https://prove2.me/theorems/858bd56c-5ab2-4f14-9c1a-9b68eabae8c3
-- title:
--   Unit At Of Is Line Gen On
-- statement:
--   Definitions and structural lemmas for Unit At Of Is Line Gen On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
section General
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end General
section Int
open CptModel
def line (v : Fin 2 → ℚ) : Lat (pt (algebraMap ℤ ℚ)) (Fin 2 → ℚ) :=
  fun x => Submodule.span (regAt _ x) (Set.range ![v])
end Int
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel


