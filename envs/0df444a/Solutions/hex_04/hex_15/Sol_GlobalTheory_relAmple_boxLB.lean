-- Prove2me | solution 1 for GlobalTheory.relAmple_boxLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:43:32.647489+00:00
-- url     : https://prove2.me/submissions/2027e0d1-9cad-4d24-9cb9-eee96b67e109

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineAndGeneratedOfWideProduct
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Theorems.hex_a7.hex_ba.Thm_GlobalTheory_Segre_IsWideProduct_resLE
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open Segre ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
theorem _root_.solution : ∀ (S : Scheme.{0}) (G' G : Over S) [GrpObj G'] [GrpObj G] (j : ℕ) (p : IsPowGrp G' G j) (L : LB G.left), L.IsLB → RelAmple G L → RelAmple G' (boxLB L p.pr) := by
  intro S G' G _ _ j p L hL hA U hU
  obtain ⟨N, hN, M, s, hs⟩ := hA U hU
  have : IsAffine U := hU
  have w₀ : IsWideProduct G'.hom (fun _ => G.hom) (fun i => (p.pr i).left) := by
    refine ⟨fun i => Over.w _, fun Z z f hf => ?_⟩
    let c : Fan (fun _ : Fin j => G) := Fan.mk (Over.mk z) (fun i => Over.homMk (f i) (hf i))
    refine ⟨(p.lim.lift c).left, ⟨Over.w (p.lim.lift c), fun i =>
      congrArg (fun q => q.left) (p.lim.fac c ⟨i⟩)⟩, fun g hg => ?_⟩
    exact congrArg (fun q => q.left) (p.lim.uniq c (Over.homMk g hg.1)
      (fun i => Over.OverMorphism.ext (hg.2 i.as)))
  have le : ∀ i, G'.hom ⁻¹ᵁ U ≤ (p.pr i).left ⁻¹ᵁ (G.hom ⁻¹ᵁ U) := fun i y hy =>
    (congrArg (fun q => q y ∈ U) (Over.w (p.pr i))).mpr hy
  have w₁ := w₀.resLE U (fun _ => G.hom ⁻¹ᵁ U) (G'.hom ⁻¹ᵁ U) (fun _ => le_rfl) le_rfl le
    (fun y hy _ => hy)
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at w₁
  set ρ : Fin j → ((G'.hom ⁻¹ᵁ U).toScheme ⟶ (G.hom ⁻¹ᵁ U).toScheme) :=
    fun i => (p.pr i).left.resLE _ _ (le i) with hρ
  have hι : ∀ i, ρ i ≫ (G.hom ⁻¹ᵁ U).ι = (G'.hom ⁻¹ᵁ U).ι ≫ (p.pr i).left :=
    fun i => Scheme.Hom.resLE_comp_ι _ _
  have le₂ : ∀ (k : Fin N → Fin j → L.ι) (i : Fin j), (powOver G' (boxLB L p.pr) U N).U k ≤
      ρ i ⁻¹ᵁ (powOver G L U N).U (fun n => k n i) := fun k i y hy =>
    Set.mem_iInter.2 fun n => (congrArg (fun q => q y ∈ L.U (k n i)) (hι i)).mpr
      (Set.mem_iInter.1 (Set.mem_iInter.1 hy n) i)
  obtain ⟨t, ht⟩ := Embeds.box (P := powOver G L U N) (P' := powOver G' (boxLB L p.pr) U N)
    (idx := fun k i n => k n i) w₁
    (exists_chart (LB.isLB_linComb (LB.isLB_linComb hL _ _) _ _)) le₂
    (fun y k k' hk hk' => by
      refine (gm_linComb (boxLB L p.pr) (fun _ : Fin N => (G'.hom ⁻¹ᵁ U).ι) (fun _ => 1) (𝟙 _) y k k' hk hk').trans ?_
      refine Eq.trans ?_ (Finset.prod_congr rfl fun i _ =>
        (gm_linComb L (fun _ : Fin N => (G.hom ⁻¹ᵁ U).ι) (fun _ => 1) (ρ i) y _ _ (le₂ k i hk) (le₂ k' i hk')).symm)
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [zpow_one]
      refine (gm_linComb L (fun i => (p.pr i).left) (fun _ => 1) (𝟙 _ ≫ (G'.hom ⁻¹ᵁ U).ι) y _ _
        (Set.mem_iInter.1 hk n) (Set.mem_iInter.1 hk' n)).trans ?_
      simp only [hι, Category.id_comp]) (s := s) hs
  have hpos : 0 < Fintype.card (Fin j → Fin (M + 1)) := Fintype.card_pos
  obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact ⟨N, hN, M', _, ht.reindex (Fintype.equivFinOfCardEq hM').symm⟩
end GlobalTheory
