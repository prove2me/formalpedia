-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.const_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:25:35.06654+00:00
-- url     : https://prove2.me/submissions/320c7e79-2ee0-4922-8d80-9ed782de5de3

import Definitions.hex_9c.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPowSt
import Definitions.hex_87.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPowAlg
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9b.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_FinOrdExists
import Definitions.hex_d6.hex_32.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPow
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_e0.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_nsmul
import Theorems.hex_21.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_y
import Theorems.hex_53.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_chain_val
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_4f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gt_mul
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_ba.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_famMult
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_7c.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_H1_phiPow_indep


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution (hG : GlobalFnsSt) {k : ℕ} (p : QkPt D F k)
    (w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p.g.b) (DegPre.lineε k))) (hw : w.IsGen)
    (u : ∀ α : D.X, LB.Gen (LB.LinComb D.P.L (DegPre.phiφ D F p.y α p.g.b) (DegPre.deltaε k)))
    (hu : ∀ α, (u α).IsGen)
    (hc : ∀ α, LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ (u α) (DegPre.zF D F).left)
      (LB.mulGen D.P.L _ _ _ _ (p.g.s α) w))
    (v : ∀ α : D.X, LB.Gen (LB.LinComb D.P.L (DegPre.deltaφ D F k α p.y) (DegPre.deltaε k)))
    (hcv : ∀ α, LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ (v α) (DegPre.zF D F).left)
      (DegPre.famMult D F k p.y α))
    (α : D.X) (z : (TF (R := R) F).left) (J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι) (hJ : Good D.P.L z J) :
    (∏ i ∈ Finset.range k, val (u (α + i • p.y))
        ((DegPre.zF D F).left ≫ (DegPre.trPt D F (p.g.b ^ (k - 1 - i))).left) z J) *
        (val (v α) (DegPre.zF D F).left z J)⁻¹ =
      (∏ i ∈ Finset.range k, hv (th D z J) k ((p.g.b ^ k) ^ i) p.g.b (p.g.b ^ (k - 1 - i)) *
        (val (p.g.s (i • p.y)) (Over.Hom.left (𝟙 (TF (R := R) F))) z J * val w (Over.Hom.left (𝟙 (TF (R := R) F))) z J)) *
      (val (GeneratorPullback.powGen D.P.L _ _ (D.psi p.y) k) ((Over.Hom.left (𝟙 (TF (R := R) F))) ≫ jFK (R := R) F) z J *
        val (GeneratorPullback.powGen D.P.L _ _ D.rigK k) ((Over.Hom.left (𝟙 (TF (R := R) F))) ≫ jFK (R := R) F) z J)⁻¹ := by
  have C : IsCub (th D (T := TF (R := R) F) z J) := isCub_cubV D.cub hJ
  have hzf : DegPre.zF D F ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  have hzp : DegPre.zF D F ≫ DegPre.prB D F = 1 := lift_snd _ _
  have hval : ∀ (χ : D.X) (j : ℕ), val (u χ) ((DegPre.zF D F).left ≫ (DegPre.trPt D F (p.g.b ^ j)).left) z J =
      hv (th D z J) k (cP D _ χ) p.g.b (p.g.b ^ j) *
        (val (p.g.s χ) (Over.Hom.left (𝟙 (TF (R := R) F))) z J * val w (Over.Hom.left (𝟙 (TF (R := R) F))) z J) := by
    intro χ j
    have e₁ : (DegPre.zF D F ≫ DegPre.trPt D F (p.g.b ^ j)) ≫ fst _ _ = 𝟙 _ := by
      rw [Category.assoc, tr_fst, hzf]
    have e₂ : (DegPre.zF D F ≫ DegPre.trPt D F (p.g.b ^ j)) ≫ DegPre.prB D F = p.g.b ^ j := by
      rw [Category.assoc, tr_pr, MonObj.comp_mul, hzp, ← Category.assoc, hzf, Category.id_comp, _root_.one_mul]
    rw [← Over.comp_left, (gen_phi hG p w hw χ).2 (u χ) (hu χ) (hc χ) _ _ z J hJ, uVal, val_mul hJ,
      ← Category.assoc _ (fst _ _) p.g.b, e₁, Category.id_comp, e₂]
    rfl
  have hfe : val (v α) (DegPre.zF D F).left z J = val (D.tau p.y α) ((Over.Hom.left (𝟙 (TF (R := R) F))) ≫ jFK (R := R) F) z J *
      (val (GeneratorPullback.powGen D.P.L _ _ (D.psi p.y) k) ((Over.Hom.left (𝟙 (TF (R := R) F))) ≫ jFK (R := R) F) z J *
        val (GeneratorPullback.powGen D.P.L _ _ D.rigK k) ((Over.Hom.left (𝟙 (TF (R := R) F))) ≫ jFK (R := R) F) z J) := by
    have e := val_corr hJ (hcv α) (𝟙 _)
    rw [val_pull hJ, Category.id_comp] at e
    exact e.trans (val_famMult (𝟙 _) hJ k p.y α)
  have hcp : ∀ i : ℕ, cP D (TF (R := R) F) (α + i • p.y) = cP D _ α * (p.g.b ^ k) ^ i := by
    intro i; rw [cPoint_add, cPoint_nsmul, cPoint_y]
  have g₁ : ∀ i : ℕ, val (p.g.s (α + i • p.y)) (Over.Hom.left (𝟙 (TF (R := R) F))) z J =
      val (p.g.s α) (Over.Hom.left (𝟙 (TF (R := R) F))) z J * val (p.g.s (i • p.y)) (Over.Hom.left (𝟙 (TF (R := R) F))) z J *
        (th D z J (cP D _ α) ((p.g.b ^ k) ^ i) p.g.b)⁻¹ := by
    intro i
    have e := gt_mul (𝟙 (TF (R := R) F)) hJ p.g α (i • p.y)
    rw [cPoint_nsmul, cPoint_y, Category.id_comp] at e
    exact eq_mul_inv_of_mul_eq e
  have g₂ := chain_val (𝟙 (TF (R := R) F)) hJ p α
  rw [Category.id_comp] at g₂
  have g₃ := phiPow_indep C k (cP D _ α) p.g.b
  rw [Finset.prod_congr rfl (fun i _ => hval (α + i • p.y) (k - 1 - i)), hfe]
  simp only [hcp, g₁, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_inv_distrib]
  apply Additive.ofMul.injective
  have a₂ := congrArg Additive.ofMul g₂
  have a₃ := congrArg Additive.ofMul g₃
  simp only [ofMul_mul, ofMul_inv, ofMul_pow] at a₂ a₃ ⊢
  linear_combination (norm := abel) a₃ - a₂
end ReciprocityTheory.ChartRestriction.G.H1
