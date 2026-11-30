-- Prove2me | Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:08:21.266798+00:00
-- url     : https://prove2.me/theorems/6192f183-d1a7-42fa-a5ff-2174ced3b2eb
-- title:
--   Prime Ideal Of From Spec
-- statement:
--   Definitions and structural lemmas for Prime Ideal Of From Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PrimeIdealOfFromSpec.lean

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition.BBase
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
def ev (ξ : Spec (CommRingCat.of Ω) ⟶ X) (U : X.Opens) (hg : genPt ξ ∈ U) : Γ(X, U) →+* Ω :=
  (Scheme.stalkClosedPointTo ξ).hom.comp (X.presheaf.germ U (genPt ξ) hg).hom
variable {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
end SheetDecomposition.BBase


