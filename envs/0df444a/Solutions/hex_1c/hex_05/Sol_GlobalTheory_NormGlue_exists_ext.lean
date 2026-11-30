-- Prove2me | solution 1 for GlobalTheory.NormGlue.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:55:23.178995+00:00
-- url     : https://prove2.me/submissions/917a0741-1a38-4f2d-a085-3565870cdb5a

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Theorems.hex_43.hex_49.Thm_GlobalTheory_NormGlue_appLE_eq_appIso
import Theorems.hex_0f.hex_b8.Thm_GlobalTheory_NormGlue_image_le
import Theorems.hex_ce.hex_3e.Thm_GlobalTheory_NormGlue_valF_comp_appIso
import Theorems.hex_5d.hex_a4.Thm_GlobalTheory_NormGlue_val_res_pullU
import Theorems.hex_14.hex_8c.Thm_GlobalTheory_regular_of_bounded_at_padicAlgCl_points
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory
open GlobalTheory.NormGlue
namespace GlobalTheory.NormGlue
theorem _root_.solution (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π]
    [LocallyOfFiniteType π] (hX : Geo.Tor.IsNormalScheme X) {Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (W : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ W) (hne : (W : Set X).Nonempty → (V : Set Y).Nonempty)
    (u : Γ(Y, V)ˣ)
    (hu : ∀ (p : ℕ) [Fact p.Prime] (x : Sp (PadicAlgCl p) ⟶ Y), IntAt f W x → Set.range x ⊆ V →
      ‖valF x V u.val‖ = 1) :
    ∃ ψ : Γ(X, W)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z), r z ∈ V → gm (r ≫ f) z W ψ = gm r z V u := by
  by_cases hW : (W : Set X).Nonempty
  · obtain ⟨y, hy⟩ := hne hW
    obtain ⟨ψ, hψ, e⟩ := (GlobalTheory.regular_of_bounded_at_padicAlgCl_points.2 X π hX (f ''ᵁ V) W (image_le _ h)
      ((f.appIso V).inv.hom u.val) ⟨f y, y, hy, rfl⟩).2 (u.isUnit.map _) (by
        intro p _ b hb hr
        have hr' : Set.range (gPt p ≫ b) ⊆ Set.range f := by
          intro t ht
          obtain ⟨s, -, rfl⟩ := hr ht
          exact ⟨s, rfl⟩
        have fac := IsOpenImmersion.lift_fac f (gPt p ≫ b) hr'
        set x := IsOpenImmersion.lift f (gPt p ≫ b) hr'
        have hx : Set.range x ⊆ V := by
          rintro _ ⟨t, rfl⟩
          have : (x ≫ f) t ∈ f ''ᵁ V := by rw [fac]; exact hr ⟨t, rfl⟩
          obtain ⟨s, hs, e⟩ := this
          have : s = x t := f.isOpenEmbedding.injective e
          exact this ▸ hs
        have := hu p x ⟨b, fac.symm, hb⟩ hx
        rw [← valF_comp_appIso f V u.val x, fac] at this
        exact this)
    have e' : Semi.res h (pullU f W hψ.unit) = u := by
      apply Units.ext
      rw [val_res_pullU, appLE_eq_appIso f W V h (image_le f h), IsUnit.unit_spec, e]
      exact Iso.inv_hom_id_apply _ _
    refine ⟨hψ.unit, fun Z r z hz => ?_⟩
    rw [← e', gm_res r z h hz, gm_pull r f z W (h hz)]
  · exact ⟨1, fun Z r z hz => (hW ⟨_, h hz⟩).elim⟩
end GlobalTheory.NormGlue
