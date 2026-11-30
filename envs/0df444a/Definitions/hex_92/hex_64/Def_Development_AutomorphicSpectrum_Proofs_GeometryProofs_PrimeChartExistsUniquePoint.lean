-- Prove2me | Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:50:18.642905+00:00
-- url     : https://prove2.me/theorems/9264743f-0dee-491b-a892-108851395e01
-- title:
--   Prime Chart Exists Unique Point
-- statement:
--   Definitions and structural lemmas for Prime Chart Exists Unique Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeChartExistsUniquePoint.lean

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
namespace GlobalTheory.CompanionTheory.Ar.ChartPrimes
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
def secVal (ξ : Spec (CommRingCat.of Ω) ⟶ X) (V : X.Opens) (hg : genPt ξ ∈ V) : Γ(X, V) →+* Ω :=
  (Scheme.stalkClosedPointTo ξ).hom.comp (X.presheaf.germ V (genPt ξ) hg).hom
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end GlobalTheory.CompanionTheory.Ar.ChartPrimes
namespace GlobalTheory.CompanionTheory.Ar
end GlobalTheory.CompanionTheory.Ar


