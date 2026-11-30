-- Prove2me | solution 1 for GlobalTheory.NormGlue.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:43:22.662189+00:00
-- url     : https://prove2.me/submissions/3680842b-d485-4253-a707-c406628e37a8

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_NormGlue_exists_generic
import Theorems.hex_8f.hex_44.Thm_GlobalTheory_NormGlue_preimage_nonempty
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_NormGlue_unit_eq_of_gm
import Theorems.hex_4e.hex_1c.Thm_GlobalTheory_NormGlue_mem_of_range
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_NormGlue_range_sub
import Theorems.hex_ef.hex_ec.Thm_GlobalTheory_NormGlue_valF_eq_of_gm
import Theorems.hex_34.hex_3b.Thm_GlobalTheory_NormGlue_range_sub_of_closedPoint
import Theorems.hex_06.hex_96.Thm_GlobalTheory_NormGlue_IntAt_mem
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_NormGlue_exists_ext
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
theorem _root_.solution (X A₀ : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π]
    (hX : Geo.Tor.IsNormalScheme X) (a : A₀ ⟶ X) [IsOpenImmersion a] (L : LB A₀) (ν : Nrm L) (hν : IsNrm L ν)
    (W : X.Opens) (W₀ : A₀.Opens) (gn : LB.Gen (L.pull W₀.ι)) (hW₀ : (W₀ : Set A₀).Nonempty) (hgen : gn.IsGen)
    (hn : ∀ (p : ℕ) [Fact p.Prime] (x : Sp (PadicAlgCl p) ⟶ W₀.toScheme), IntAt (W₀.ι ≫ a) W x → NormOne ν gn x) :
    ∃ s : ∀ j, Γ(A₀, L.U j ⊓ a ⁻¹ᵁ W)ˣ,
      (∀ (y : A₀) (j j' : L.ι), y ∈ L.U j → y ∈ L.U j' → a y ∈ W →
        gm (𝟙 A₀) y _ (s j) = gm (𝟙 A₀) y _ (L.g j j') * gm (𝟙 A₀) y _ (s j')) ∧
      ∀ (p : ℕ) [Fact p.Prime] (x : Sp (PadicAlgCl p) ⟶ A₀) (j : L.ι), IntAt a W x → Set.range x ⊆ L.U j →
        Set.range x ⊆ W₀ → ‖valF x _ (s j).val‖ * ν p x j = 1 := by
  obtain ⟨y₀, hy₀⟩ := hW₀
  haveI : Nonempty A₀ := ⟨y₀⟩
  haveI : IsIntegral A₀ := isIntegral_of_isOpenImmersion a
  haveI : Nonempty W₀.toScheme := ⟨⟨y₀, hy₀⟩⟩
  haveI : IsIntegral W₀.toScheme := isIntegral_of_isOpenImmersion W₀.ι
  obtain ⟨ξ, hξ⟩ := exists_generic W₀.toScheme
  have key : ∀ j, ∃ s : Γ(A₀, L.U j ⊓ a ⁻¹ᵁ W)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ W₀.toScheme) (z : Z),
      W₀.ι (r z) ∈ L.U j → a (W₀.ι (r z)) ∈ W →
      gm (r ≫ W₀.ι) z _ s = gm r z ((L.pull W₀.ι).U (fun _ => j)) (gn.s (fun _ => j)) := by
    intro j
    obtain ⟨ψ, hψ⟩ := exists_ext X π hX (W₀.ι ≫ a) (a ''ᵁ (L.U j ⊓ a ⁻¹ᵁ W))
      ((L.pull W₀.ι).U (fun _ => j) ⊓ (W₀.ι ≫ a) ⁻¹ᵁ W)
      (fun y hy => ⟨W₀.ι y, ⟨mem_pull.1 hy.1, hy.2⟩, rfl⟩)
      (by
        rintro ⟨_, y, hy, rfl⟩
        obtain ⟨t, ht⟩ := preimage_nonempty W₀.ι ξ (U := L.U j ⊓ a ⁻¹ᵁ W) ⟨y, hy⟩
        exact ⟨t, mem_pull.2 ht.1, ht.2⟩)
      (Semi.res inf_le_left (gn.s (fun _ => j))) (by
        rintro p _ x ⟨b, hb, c, hc, hcb⟩ hx
        let z : Sp (PadicAlgCl p) := IsLocalRing.closedPoint _
        have hr : Set.range b ⊆ Set.range a :=
          range_sub_of_closedPoint b a.isOpenEmbedding.isOpen_range ⟨c, hcb⟩
        have fac := IsOpenImmersion.lift_fac a b hr
        set b' := IsOpenImmersion.lift a b hr
        have hb' : gPt p ≫ b' = x ≫ W₀.ι := by
          rw [← cancel_mono a, Category.assoc, fac, hb, Category.assoc]
        have hc' : b' (cPt p) = c := a.isOpenEmbedding.injective
          ((congrArg (fun q : Sp (OO p) ⟶ X => q (cPt p)) fac).trans hcb.symm)
        have h1 := hν.int p b' j (hc' ▸ hc.1)
        have h2 := hn p x ⟨b, hb, hcb ▸ hc.2⟩ (fun _ => j) (fun t ht => (hx ht).1)
        rw [Fintype.prod_unique, zpow_one, ← hb', h1, _root_.mul_one] at h2
        rw [← h2]
        exact congrArg _ (valF_eq_of_gm z (mem_of_range hx z) (mem_of_range hx z).1
          (gm_res x z _ (mem_of_range hx z) _)))
    refine ⟨Semi.res (a.preimage_image_eq _).ge (pullU a _ ψ), fun Z r z h₁ h₂ => ?_⟩
    have hm : (r ≫ W₀.ι) z ∈ L.U j ⊓ a ⁻¹ᵁ W := ⟨h₁, h₂⟩
    have hm' : r z ∈ (L.pull W₀.ι).U (fun _ => j) ⊓ (W₀.ι ≫ a) ⁻¹ᵁ W := ⟨mem_pull.2 h₁, h₂⟩
    rw [gm_res _ z _ hm, gm_pull (r ≫ W₀.ι) a z (a ''ᵁ (L.U j ⊓ a ⁻¹ᵁ W)) ⟨_, hm, rfl⟩, Category.assoc, hψ Z r z hm', gm_res r z _ hm']
  choose s hs using key
  refine ⟨s, fun y j j' hj hj' hy => ?_, fun p _ x j hx hj h₀ => ?_⟩
  · have l₁ : L.U j ⊓ L.U j' ⊓ a ⁻¹ᵁ W ≤ L.U j ⊓ a ⁻¹ᵁ W := inf_le_inf_right _ inf_le_left
    have l₂ : L.U j ⊓ L.U j' ⊓ a ⁻¹ᵁ W ≤ L.U j' ⊓ a ⁻¹ᵁ W := inf_le_inf_right _ inf_le_right
    have e : Semi.res l₁ (s j) = Semi.res inf_le_left (L.g j j') * Semi.res l₂ (s j') := by
      refine unit_eq_of_gm W₀.ι ξ hξ fun hm => ?_
      rw [map_mul, gm_res _ ξ _ hm, gm_res _ ξ _ hm, gm_res _ ξ _ hm]
      have e₁ := hs j _ (𝟙 _) ξ hm.1.1 hm.2
      have e₂ := hs j' _ (𝟙 _) ξ hm.1.2 hm.2
      have e₃ := gen_trans hgen (𝟙 _) ξ (j := fun _ => j) (j' := fun _ => j') (mem_pull.2 hm.1.1) (mem_pull.2 hm.1.2)
      rw [trF, Fintype.prod_unique, zpow_one] at e₃
      rw [Category.id_comp] at e₁ e₂ e₃
      rw [e₁, e₂]
      exact e₃
    have hm : (𝟙 A₀ : A₀ ⟶ A₀) y ∈ L.U j ⊓ L.U j' ⊓ a ⁻¹ᵁ W := ⟨⟨hj, hj'⟩, hy⟩
    have := congrArg (gm (𝟙 A₀) y _) e
    rwa [map_mul, gm_res _ y _ hm, gm_res _ y _ hm, gm_res _ y _ hm] at this
  · let z : Sp (PadicAlgCl p) := IsLocalRing.closedPoint _
    have hr : Set.range x ⊆ Set.range W₀.ι := by rw [Scheme.Opens.range_ι]; exact h₀
    have fac := IsOpenImmersion.lift_fac W₀.ι x hr
    generalize IsOpenImmersion.lift W₀.ι x hr = x' at fac
    subst fac
    have h₁ : W₀.ι (x' z) ∈ L.U j := mem_of_range hj z
    have h₂ : a (W₀.ι (x' z)) ∈ W := IntAt_mem hx z
    obtain ⟨b, hb, hc⟩ := hx
    have h := hn p x' ⟨b, hb.trans (Category.assoc _ _ _), hc⟩ (fun _ => j) (range_sub z (mem_pull.2 h₁))
    rw [Fintype.prod_unique, zpow_one] at h
    rw [← h, valF_eq_of_gm z (show (x' ≫ W₀.ι) z ∈ L.U j ⊓ a ⁻¹ᵁ W from ⟨h₁, h₂⟩) (mem_pull.2 h₁) (hs j _ x' z h₁ h₂)]
end GlobalTheory.NormGlue
