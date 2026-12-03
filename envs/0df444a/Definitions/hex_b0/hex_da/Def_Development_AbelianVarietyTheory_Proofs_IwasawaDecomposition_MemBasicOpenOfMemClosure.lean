-- Prove2me | Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:42.884956+00:00
-- url     : https://prove2.me/theorems/b0da6125-eaf0-56e2-bc17-02ffad38a3aa
-- title:
--   Mem Basic Open Of Mem Closure
-- statement:
--   Definitions and structural lemmas for Mem Basic Open Of Mem Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
namespace GlobalTheory.BasicOpenLocalExtension
theorem le_preimage_top {X Y : Scheme.{0}} (f : X ⟶ Y) (U : X.Opens) : U ≤ f ⁻¹ᵁ ⊤ := le_top
section Proj
open HomogeneousLocalization
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
def ratio {r a : A} (hr : r ∈ 𝒜 1) (ha : a ∈ 𝒜 1) : Γ(Proj 𝒜, Proj.basicOpen 𝒜 r) :=
  Proj.awayToSection 𝒜 r (Away.isLocalizationElem hr ha)
end Proj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
end GlobalTheory.BasicOpenLocalExtension


