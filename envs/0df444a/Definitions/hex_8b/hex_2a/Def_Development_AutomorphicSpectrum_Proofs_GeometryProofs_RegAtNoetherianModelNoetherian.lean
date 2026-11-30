-- Prove2me | Definitions.hex_8b.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherian
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherian
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:09:29.824789+00:00
-- url     : https://prove2.me/theorems/8b2a3c51-b7a8-4e09-b30c-b4ac5c573972
-- title:
--   Reg At Noetherian Model Noetherian
-- statement:
--   Definitions and structural lemmas for Reg At Noetherian Model Noetherian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegAtNoetherianModelNoetherian.lean

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.CoordNoeth
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
def secVal (ξ : Spec (CommRingCat.of Ω) ⟶ X) (U : X.Opens) (h : genPt ξ ∈ U) : Γ(X, U) →+* Ω :=
  (X.presheaf.germ U (genPt ξ) h ≫ Scheme.stalkClosedPointTo ξ).hom
end GlobalTheory.CompanionTheory.Ar.CoordNoeth
end


