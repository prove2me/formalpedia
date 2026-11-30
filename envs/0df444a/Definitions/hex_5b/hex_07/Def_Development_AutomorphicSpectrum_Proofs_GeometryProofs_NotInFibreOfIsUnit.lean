-- Prove2me | Definitions.hex_5b.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NotInFibreOfIsUnit
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_NotInFibreOfIsUnit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:52:50.481802+00:00
-- url     : https://prove2.me/theorems/5b070b6b-2c1a-4858-a1fd-e301f5c0b5ee
-- title:
--   Not In Fibre Of Is Unit
-- statement:
--   Definitions and structural lemmas for Not In Fibre Of Is Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NotInFibreOfIsUnit.lean

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
end GlobalTheory.CompanionTheory.Ar


