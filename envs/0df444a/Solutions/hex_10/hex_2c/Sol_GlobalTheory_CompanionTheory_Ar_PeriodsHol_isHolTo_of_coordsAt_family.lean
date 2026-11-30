-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PeriodsHol.isHolTo_of_coordsAt_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:49:31.241039+00:00
-- url     : https://prove2.me/submissions/1408b565-8f60-49e9-a219-afe7691529fd

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_17.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartFamilyOf
import Definitions.hex_87.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicCoordsOfGenericPoint
import Theorems.hex_38.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_ChartHol_isHolTo_of_coordsAt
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PeriodsHol
namespace GlobalTheory.CompanionTheory.Ar.PeriodsHol
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω), CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → (∀ q : X, genPt ξ ⤳ q) → ∀ (n : ℕ) (B : Set (Fin n → ℂ)) (w : (Fin n → ℂ) → (Σ k, J k) → ℂ) (p : (Fin n → ℂ) → (Sp ℂ ⟶ X)), IsOpen B → DifferentiableOn ℂ w B → (∀ u ∈ B, CoordsAt ξ y (p u) (w u)) → IsHolTo B p := by
  intro X Ω _ ξ K _ J _ y htie hall n B w p hB hw hco
  exact GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.ChartHol.isHolTo_of_coordsAt htie hall hB
    (fun q => (differentiableOn_pi.1 hw) q) hco
end GlobalTheory.CompanionTheory.Ar.PeriodsHol
