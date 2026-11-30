-- Prove2me | Definitions.hex_a0.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedSpan
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedSpan
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:30:04.740675+00:00
-- url     : https://prove2.me/theorems/a0528b93-fc25-4ad0-ac5c-cebe2b020640
-- title:
--   Adapted Span
-- statement:
--   Definitions and structural lemmas for Adapted Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdaptedSpan.lean

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.AdaptedSpan
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
section
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module Ω V]
  {L : Lat ξ V} {ρ : 𝓞 E →+* Module.End Ω V} {bar : 𝓞 E ≃+* 𝓞 E} {r : ℕ}
end
end GlobalTheory.CompanionTheory.Ar.Flat.AdaptedSpan


