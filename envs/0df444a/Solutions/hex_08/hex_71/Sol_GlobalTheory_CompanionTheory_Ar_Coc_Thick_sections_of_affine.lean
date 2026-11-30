-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Thick.sections_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:49:06.668125+00:00
-- url     : https://prove2.me/submissions/bd520166-2a2f-4a81-9d60-7bb3facf7668

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
import Theorems.hex_10.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_app_res
import Theorems.hex_7a.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_res_res
import Theorems.hex_56.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_le_iSup_aff
import Theorems.hex_72.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_ext_aff
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick
variable {Y Z : Scheme.{0}} (π : Y ⟶ Z) {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Coc.Thick
theorem _root_.solution (e : ∀ U : Z.Opens, Fin n → Γ(Y, π ⁻¹ᵁ U))
    (he : ∀ (U V : Z.Opens) (h : U ≤ V) (i : Fin n),
      (Y.presheaf.map (homOfLE (π.preimage_mono h)).op).hom (e V i) = e U i)
    (haff : ∀ U : Z.Opens, IsAffineOpen U → ∀ f : Γ(Y, π ⁻¹ᵁ U),
      ∃! c : Fin n → Γ(Z, U), f = ∑ i, (π.app U).hom (c i) * e U i)
    (W : Z.Opens) (f : Γ(Y, π ⁻¹ᵁ W)) :
    ∃! c : Fin n → Γ(Z, W), f = ∑ i, (π.app W).hom (c i) * e W i := by
  have res : ∀ (U V : Z.Opens) (h : U ≤ V) (g : Γ(Y, π ⁻¹ᵁ V)) (c : Fin n → Γ(Z, V)),
      g = ∑ i, (π.app V).hom (c i) * e V i →
      (Y.presheaf.map (homOfLE (π.preimage_mono h)).op).hom g =
        ∑ i, (π.app U).hom ((Z.presheaf.map (homOfLE h).op).hom (c i)) * e U i := by
    intro U V h g c hg
    rw [hg, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, app_res π h, he U V h]
  have uniq : ∀ (V : Z.Opens) (g : Γ(Y, π ⁻¹ᵁ V)) (c c' : Fin n → Γ(Z, V)),
      g = ∑ i, (π.app V).hom (c i) * e V i → g = ∑ i, (π.app V).hom (c' i) * e V i → c = c' := by
    intro V g c c' h h'
    funext i
    refine ext_aff _ _ fun U hU hUV => ?_
    exact congrFun ((haff U hU _).unique (res U V hUV g c h) (res U V hUV g c' h')) i
  let Ix := {V : Z.Opens // IsAffineOpen V ∧ V ≤ W}
  have ex : ∀ a : Ix, ∃ c : Fin n → Γ(Z, a.1),
      (Y.presheaf.map (homOfLE (π.preimage_mono a.2.2)).op).hom f =
        ∑ i, (π.app a.1).hom (c i) * e a.1 i := fun a => (haff a.1 a.2.1 _).exists
  choose cf hcf using ex
  have compat : ∀ (a b : Ix) (j : Fin n) (U : Z.Opens), IsAffineOpen U → ∀ (ha : U ≤ a.1) (hb : U ≤ b.1),
      (Z.presheaf.map (homOfLE ha).op).hom (cf a j) = (Z.presheaf.map (homOfLE hb).op).hom (cf b j) := by
    intro a b j U hU ha hb
    have h1 := res U a.1 ha _ _ (hcf a)
    have h2 := res U b.1 hb _ _ (hcf b)
    rw [res_res] at h1 h2
    exact congrFun ((haff U hU _).unique h1 h2) j
  have glue : ∀ j : Fin n, ∃ s : Γ(Z, W), ∀ a : Ix, (Z.presheaf.map (homOfLE a.2.2).op).hom s = cf a j := by
    intro j
    obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' Z.sheaf (fun a : Ix => a.1) W (fun a => homOfLE a.2.2)
      (le_iSup_aff W) (fun a => cf a j) (by
        intro a b
        refine ext_aff _ _ fun U hU hUV => ?_
        have ha : U ≤ a.1 := hUV.trans inf_le_left
        have hb : U ≤ b.1 := hUV.trans inf_le_right
        refine (res_res hUV inf_le_left _).trans (Eq.trans ?_ (res_res hUV inf_le_right _).symm)
        exact compat a b j U hU ha hb)
    exact ⟨s, hs⟩
  choose s hs using glue
  refine ⟨s, ?_, fun c hc => ?_⟩
  · refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf (fun a : Ix => π ⁻¹ᵁ a.1) (π ⁻¹ᵁ W)
      (fun a => homOfLE (π.preimage_mono a.2.2)) ?_ _ _ fun a => ?_
    · intro y hy
      obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 (le_iSup_aff W hy)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨a, ha⟩
    · refine (hcf a).trans (Eq.trans ?_ (res a.1 W a.2.2 _ s rfl).symm)
      exact Finset.sum_congr rfl fun i _ => by rw [hs i a]
  · exact uniq W f c s hc (by
      refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf (fun a : Ix => π ⁻¹ᵁ a.1) (π ⁻¹ᵁ W)
        (fun a => homOfLE (π.preimage_mono a.2.2)) ?_ _ _ fun a => ?_
      · intro y hy
        obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 (le_iSup_aff W hy)
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨a, ha⟩
      · refine (hcf a).trans (Eq.trans ?_ (res a.1 W a.2.2 _ s rfl).symm)
        exact Finset.sum_congr rfl fun i _ => by rw [hs i a])
end GlobalTheory.CompanionTheory.Ar.Coc.Thick
