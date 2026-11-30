-- Prove2me | Definitions.hex_b4.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:59:00.155491+00:00
-- url     : https://prove2.me/theorems/b43f4e8f-90f5-5bd9-9b9e-1c97126d6051
-- title:
--   Base Unif Defs B
-- statement:
--   Definitions and structural lemmas for Base Unif Defs B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifDefsB.lean

import Definitions.hex_d4.hex_3d.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefs
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
def HolCoord : Prop :=
  ∀ (Z : Scheme.{0}) (n g : ℕ) (B : Set (Fin n → ℂ)) (e : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ Z)) (A : Type) [CommRing A]
    (v : Sp (DualNumber A) ⟶ Z) (ψ : (Fin n → ℂ) → (A →+* ℂ)) (w : (Fin n → ℂ) → Fin g → ℂ), IsOpen B →
    IsHolTo (B ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => e bz.1 bz.2) →
    (∀ a, DifferentiableOn ℂ (fun t => ψ t a) B) →
    (∀ t ∈ B, IsDerivAt0 (e t) (w t) (spMap (dualMap (ψ t)) ≫ v)) →
    (∀ t ∈ B, ∀ w₁ w₂ u, IsDerivAt0 (e t) w₁ u → IsDerivAt0 (e t) w₂ u → w₁ = w₂) →
    ∀ t₀ ∈ B, AnalyticAt ℂ w t₀
end SheetDecomposition


