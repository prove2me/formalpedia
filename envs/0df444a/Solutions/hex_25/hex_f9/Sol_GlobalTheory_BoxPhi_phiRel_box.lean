-- Prove2me | solution 1 for GlobalTheory.BoxPhi.phiRel_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:18:41.337717+00:00
-- url     : https://prove2.me/submissions/0c8ca94d-10ef-4123-9b91-bb2d20c30350

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxSec
import Theorems.hex_b8.hex_c8.Thm_GlobalTheory_BoxPhi_exists_box_gen
import Theorems.hex_5b.hex_29.Thm_GlobalTheory_BoxPhi_zF_pr
import Theorems.hex_4c.hex_15.Thm_GlobalTheory_BoxPhi_trPt_pr
import Theorems.hex_9a.hex_9b.Thm_GlobalTheory_BoxPhi_line_pr
import Theorems.hex_e6.hex_42.Thm_GlobalTheory_BoxPhi_form_zero
import Theorems.hex_46.hex_16.Thm_GlobalTheory_BoxPhi_fam_val
import Theorems.hex_ec.hex_b3.Thm_GlobalTheory_BoxPhi_alg_fin
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_eb.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_box_gen_val
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_29.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_surj_appTop
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_fb.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxPhi
namespace GlobalTheory.BoxPhi
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (j : ℕ) (D D' : DegPre R) (pD : IsPowDeg D' D j) (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ) (p' : QkPt D' F k) (p : Fin j → QkPt D F k), IsBoxQk pD F k p' p → ∀ w : ∀ i, LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F (p i).g.b) (DegPre.lineε k)), (∀ i, (w i).IsGen) → ∃ w' : LB.Gen (LB.LinComb D'.P.L (DegPre.lineφ D' F p'.g.b) (DegPre.lineε k)), w'.IsGen ∧ ∀ (s s₁ : Fin j → Fam D F k) (S S₁ : Fam D' F k), (∀ i, PhiRel D F k (p i) (w i) (s i) (s₁ i)) → IsBoxFam pD F k S s → IsBoxFam pD F k S₁ s₁ → PhiRel D' F k p' w' S S₁ := by
  intro hG R _ _ j D D' pD F _ _ k p' p hp w hw
  obtain ⟨hy, hb, hg⟩ := hp
  obtain ⟨w', hw', vw⟩ := exists_box_gen D.P.isLB D'.P.isLB pD.w pD.w_gen
    (fun i => line_pr pD i p'.g.b (p i).g.b (hb i)) w hw
  refine ⟨w', hw', fun s s₁ S S₁ hs hS hS₁ α' u' hu' hc' => ?_⟩
  choose u hu hc using fun i => (gen_phi hG (p i) (w i) (hw i) (pD.xe α' i)).1
  have hx : ∀ i, pD.xe (α' + p'.y) i = pD.xe α' i + (p i).y := fun i => by rw [map_add, hy]; rfl
  have ht : ∀ i, (DegPre.trPt D' F p'.g.b).left ≫ prB pD F i = prB pD F i ≫ (DegPre.trPt D F (p i).g.b).left := fun i => by
    have := congrArg (fun q => q.left) (trPt_pr pD i p'.g.b)
    rw [hb i] at this
    exact this
  have hφ : ∀ i a, DegPre.phiφ D' F p'.y α' p'.g.b a ≫ (pD.pw.pr i).left =
      prB pD F i ≫ DegPre.phiφ D F (p i).y (pD.xe α' i) (p i).g.b a := by
    rintro i (a | a)
    · exact ((hS (α' + p'.y)).choose i a).trans (by rw [hx]; rfl)
    · show ((DegPre.trPt D' F p'.g.b).left ≫ DegPre.famφ D' F α' a) ≫ _ =
        _ ≫ (DegPre.trPt D F (p i).g.b).left ≫ DegPre.famφ D F (pD.xe α' i) a
      rw [Category.assoc, (hS α').choose i a, ← Category.assoc, ht, Category.assoc]
  obtain ⟨v, hv, vv⟩ := exists_box_gen D.P.isLB D'.P.isLB pD.w pD.w_gen hφ u hu
  have z₁ : DegPre.zF D' F ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  have huv := gen_unique D'.P.isLB (fst (TF (R := R) F) D'.P.A).left (DegPre.zF D' F).left
    (congrArg (fun q => q.left) z₁) (surj_appTop D' F hG) hu' hv (fun y J' hJ' => by
      choose J hJ using fun χ : (TF (R := R) F).left ⟶ D.P.A.left => exists_chart D.P.isLB (χ y)
      have hJ : Good D.P.L y J := hJ
      have e₁ := val_corr hJ' hc' (𝟙 _)
      rw [val_pull hJ', Category.id_comp, val_mul hJ'] at e₁
      have e₂ := vv _ (DegPre.zF D' F).left y J J' hJ hJ'
      have e₃ := vw _ (𝟙 _) y J J' hJ hJ'
      obtain ⟨hψ, H⟩ := hg α'
      have e₄ : (∏ a, om pD.w y J J' (DegPre.gtφ D' F p'.g.b α' a) ^ DegPre.gtε a) * val (p'.g.s α') (𝟙 _) y J' =
          ∏ i, val ((p i).g.s (pD.xe α' i)) (𝟙 _) y J :=
        box_gen_val pD.w hψ _ (fun i => (p i).g.s (pD.xe α' i)) H y hJ hJ'
      have e₅ : ∀ i, val (u i) ((DegPre.zF D' F).left ≫ prB pD F i) y J =
          val ((p i).g.s (pD.xe α' i)) (𝟙 _) y J * val (w i) (𝟙 _) y J := fun i => by
        have := val_corr hJ (hc i) (𝟙 _)
        rw [val_pull hJ, Category.id_comp, val_mul hJ] at this
        have z : (DegPre.zF D' F).left ≫ prB pD F i = (DegPre.zF D F).left := congrArg (fun q => q.left) (zF_pr (F := F) pD i)
        rw [z]
        exact this
      simp only [Category.id_comp] at e₃
      rw [form_zero, Finset.prod_congr rfl (fun i _ => e₅ i), Finset.prod_mul_distrib, ← e₄, ← e₃,
        _root_.mul_mul_mul_comm, ← e₁] at e₂
      exact (mul_left_cancel e₂).symm)
  refine (secRel_iff D'.P.isLB _ _ _ _ _ _ _ _ _ u').2 fun y J' hJ' => ?_
  choose J hJ using fun χ : (DegPre.BF D' F).left ⟶ D.P.A.left => exists_chart D.P.isLB (χ y)
  have hJ : Good D.P.L y J := hJ
  have e₁ := fam_val pD hS₁ (α' + p'.y) (𝟙 _) y hJ hJ'
  have e₂ := fam_val pD hS α' (𝟙 _ ≫ (DegPre.trPt D' F p'.g.b).left) y hJ hJ'
  have e₃ := vv _ (𝟙 _) y J J' hJ hJ'
  have e₄ : ∀ i, sval ((s₁ i).s (pD.xe (α' + p'.y) i)) (𝟙 _ ≫ prB pD F i) y J =
      sval ((s i).s (pD.xe α' i)) ((𝟙 _ ≫ (DegPre.trPt D' F p'.g.b).left) ≫ prB pD F i) y J *
        (val (u i) (𝟙 _ ≫ prB pD F i) y J).val := fun i => by
    rw [hx, Category.assoc, ht, ← Category.assoc]
    exact (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ (u i)).1 (hs i _ (u i) (hu i) (hc i)) _ _ y J hJ
  have e₅ : ∏ a, om pD.w y J J' (𝟙 _ ≫ DegPre.phiφ D' F p'.y α' p'.g.b a) ^ DegPre.deltaε k a =
      (∏ a, om pD.w y J J' (𝟙 _ ≫ DegPre.famφ D' F (α' + p'.y) a) ^ DegPre.famε k a) *
      (∏ a, om pD.w y J J' ((𝟙 _ ≫ (DegPre.trPt D' F p'.g.b).left) ≫ DegPre.famφ D' F α' a) ^ DegPre.famε k a)⁻¹ := by
    simp only [Category.assoc]
    exact prod_sum₂ (K := Fin 4) (K' := Fin 4) _ rfl (prod_neg _ _ rfl)
  rw [Finset.prod_congr rfl (fun i _ => e₄ i), Finset.prod_mul_distrib, ← e₂, ← Units.coe_prod, ← e₃, e₅,
    ← huv _ _ y J' hJ'] at e₁
  exact alg_fin e₁
end GlobalTheory.BoxPhi
