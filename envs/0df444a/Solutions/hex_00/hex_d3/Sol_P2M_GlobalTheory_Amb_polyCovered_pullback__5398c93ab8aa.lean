-- Prove2me | solution 1 for P2M_GlobalTheory_Amb_polyCovered_pullback__5398c93ab8aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:15:51.70521+00:00
-- url     : https://prove2.me/submissions/236f8a59-3d3d-4b32-8144-c2c957aa5e4f

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
import Theorems.hex_60.hex_7a.Thm_GlobalTheory_Amb_isOpenImmersion_prodChart
import Theorems.hex_f5.hex_c7.Thm_GlobalTheory_Amb_prodChart_str
import Theorems.hex_c7.hex_a9.Thm_GlobalTheory_Amb_range_prodChart
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]
variable {X Y : Scheme.{0}} (f : X ⟶ Sp k) (g : Y ⟶ Sp k) {σ τ : Type}
variable {f g} {e : Sp (MvPolynomial σ k) ⟶ X} {e' : Sp (MvPolynomial τ k) ⟶ Y}
  {he : e ≫ f = spMap (MvPolynomial.C : k →+* MvPolynomial σ k)}
  {he' : e' ≫ g = spMap (MvPolynomial.C : k →+* MvPolynomial τ k)}
namespace GlobalTheory.Amb
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Sp k) (g : Y ⟶ Sp k) (a b : ℕ) (hf : PolyCovered f a)
    (hg : PolyCovered g b) : PolyCovered (pullback.fst f g ≫ f) (a + b) := by
  obtain ⟨ξ, hξ, hX⟩ := hf
  obtain ⟨η, hη, hY⟩ := hg
  have heq : f ξ = g η := ((hξ (g η)).antisymm (hη (f ξ))).eq
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback ξ η heq
  refine ⟨z, fun y => ?_, fun x => ?_⟩
  · rw [Scheme.Hom.comp_apply, hz1]
    exact hξ y
  · obtain ⟨σ, _, e, he1, he2, he3, hxe, hξe⟩ := hX (pullback.fst f g x)
    obtain ⟨τ, _, e', he1', he2', he3', hxe', hηe'⟩ := hY (pullback.snd f g x)
    refine ⟨τ ⊕ σ, inferInstance, prodChart f g e e' he3 he3', isOpenImmersion_prodChart, ?_, prodChart_str, ?_, ?_⟩
    · rw [Fintype.card_sum, he2, he2', add_comm]
    · rw [range_prodChart]
      exact ⟨hxe, hxe'⟩
    · rw [range_prodChart]
      refine ⟨?_, ?_⟩
      · show pullback.fst f g z ∈ Set.range e
        rw [hz1]; exact hξe
      · show pullback.snd f g z ∈ Set.range e'
        rw [hz2]; exact hηe'
end GlobalTheory.Amb
