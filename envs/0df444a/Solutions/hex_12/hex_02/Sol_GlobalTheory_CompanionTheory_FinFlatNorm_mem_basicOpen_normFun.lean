-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinFlatNorm.mem_basicOpen_normFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:52.771224+00:00
-- url     : https://prove2.me/submissions/ad89ef00-7be8-4ab0-ab5a-cd5aa5eab3fa

import Mathlib
import Definitions.hex_86.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFlatLocallyFreeAffine
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormMapRestrictionCompatible
import Theorems.hex_51.hex_65.Thm_GlobalTheory_CompanionTheory_FinFlatNorm_resG_normFun_free
import Theorems.hex_e9.hex_6f.Thm_GlobalTheory_FlatNorm_exists_preimage_le
import Theorems.hex_78.hex_0d.Thm_GlobalTheory_FlatNorm_isUnit_of_nm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.FinFlatNorm
open TopologicalSpace GlobalTheory.FiniteAmple GlobalTheory.LB ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
  ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LBGerm
open GlobalTheory.FlatNorm (nm nm_of_isPushout isUnit_of_nm exists_preimage_le)
variable {X Y : Scheme.{0}} (π : Y ⟶ X) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
private theorem basicOpen_resG_eq_inf_basicOpen {Z : Scheme.{0}} {U V : Z.Opens} (h : V ≤ U) (f : Γ(Z, U)) :
    Z.basicOpen (resG Z h f) = V ⊓ Z.basicOpen f :=
  Z.basicOpen_res f (homOfLE h).op
private theorem isUnit_resG_of_le_basicOpen' {Z : Scheme.{0}} {U V : Z.Opens} (h : V ≤ U) (f : Γ(Z, U))
    (hV : V ≤ Z.basicOpen f) : IsUnit (resG Z h f) := by
  rw [← resG_resG (Z.basicOpen_le f) hV f]
  exact (RingedSpace.isUnit_res_basicOpen _ f).map (resG Z hV)
end GlobalTheory.CompanionTheory.FinFlatNorm
end
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinFlatNorm
open TopologicalSpace GlobalTheory.FiniteAmple GlobalTheory.LB ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
  ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LBGerm
open GlobalTheory.FlatNorm (nm nm_of_isPushout isUnit_of_nm exists_preimage_le)
variable {X Y : Scheme.{0}} (π : Y ⟶ X) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
namespace GlobalTheory.CompanionTheory.FinFlatNorm
theorem _root_.solution {V : X.Opens} (b : Γ(Y, π ⁻¹ᵁ V)) {x : X} (hx : x ∈ V) :
    x ∈ X.basicOpen (normFun π V b) ↔ ∀ y, π y = x → y ∈ Y.basicOpen b := by
  obtain ⟨W, hW, hxW, hWV, hF⟩ := exists_finFree_app_of_finitePresentation π hx
  have e0 := resG_normFun_free π b ⟨W, hW, hWV, hF⟩
  have key : x ∈ X.basicOpen (normFun π V b) ↔
      x ∈ X.basicOpen (nm (π.app W).hom (resG Y (π.preimage_mono hWV) b)) := by
    rw [← e0, basicOpen_resG_eq_inf_basicOpen]
    exact ⟨fun h => ⟨hxW, h⟩, fun h => h.2⟩
  rw [key]
  constructor
  · intro hx' y hy
    obtain ⟨W'', hW'', hxW'', hle, hF''⟩ := exists_finFree_app_of_finitePresentation π hx'
    have hW''W : W'' ≤ W := hle.trans (X.basicOpen_le _)
    have hu := isUnit_resG_of_le_basicOpen' hW''W _ hle
    rw [resG_nm π hW hW'' hW''W hF, resG_resG] at hu
    have hu' := isUnit_of_nm hF'' hu
    have hy'' : y ∈ Y.basicOpen (resG Y (π.preimage_mono (hW''W.trans hWV)) b) := by
      rw [Y.basicOpen_of_isUnit hu']
      show π y ∈ W''
      rw [hy]
      exact hxW''
    rw [basicOpen_resG_eq_inf_basicOpen] at hy''
    exact hy''.2
  · intro hall
    have hall' : ∀ y, π y = x → y ∈ Y.basicOpen (resG Y (π.preimage_mono hWV) b) := by
      intro y hy
      rw [basicOpen_resG_eq_inf_basicOpen]
      refine ⟨?_, hall y hy⟩
      show π y ∈ W
      rw [hy]
      exact hxW
    obtain ⟨V', hxV', hV'⟩ := exists_preimage_le π hall'
    obtain ⟨W'', hW'', hxW'', hle, hF''⟩ :=
      exists_finFree_app_of_finitePresentation π (U := W ⊓ V') ⟨hxW, hxV'⟩
    have hW''W : W'' ≤ W := hle.trans inf_le_left
    have hu := isUnit_resG_of_le_basicOpen' (π.preimage_mono hW''W) (resG Y (π.preimage_mono hWV) b)
      ((π.preimage_mono (hle.trans inf_le_right)).trans hV')
    have hu2 := hu.map (nm (π.app W'').hom)
    rw [← resG_nm π hW hW'' hW''W hF] at hu2
    have h3 : x ∈ X.basicOpen (resG X hW''W (nm (π.app W).hom (resG Y (π.preimage_mono hWV) b))) := by
      rw [X.basicOpen_of_isUnit hu2]
      exact hxW''
    rw [basicOpen_resG_eq_inf_basicOpen] at h3
    exact h3.2
end GlobalTheory.CompanionTheory.FinFlatNorm
