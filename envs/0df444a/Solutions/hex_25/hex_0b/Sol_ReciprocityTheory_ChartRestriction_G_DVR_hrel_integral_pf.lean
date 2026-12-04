-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.hrel_integral_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:07:49.269681+00:00
-- url     : https://prove2.me/submissions/cc66c499-beeb-49ce-93f2-5b5ee70a4b06

import Definitions.hex_7c.hex_62.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsAtScale
import Definitions.hex_27.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RValuePf
import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_7b.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdScalB
import Definitions.hex_bd.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_HrelPf
import Theorems.hex_d7.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hr_secScal_sval
import Theorems.hex_fa.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hr_gs_zero
import Theorems.hex_5d.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hr_prB_app_injective
import Theorems.hex_26.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hr_form
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_03.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_toUnit_TK_left
import Theorems.hex_c3.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_zF_fst
import Theorems.hex_b5.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_zF_prB
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_a2.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ps_gs_scal
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_78.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rFac_zero_pf
import Theorems.hex_29.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_surj_appTop
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_fb.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable (D : DegData V (maximalIdeal V)) {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hGF : GlobalFnsSt) (oa : D.toPre.OAct O) (a : O) (N : ℕ) (hN : a * star a = (N : O))
    (hN1 : 1 ≤ N) (k : ℕ)
    (X : LB.Gen (LB.LinComb D.toPre.P.L (K := Fin 2) ![𝟙 D.toPre.P.A.left, (oa.onB.act a).left]
      ![((k * N : ℕ) : ℤ), -(k : ℤ)])) (hX : X.IsGen)
    (hXn : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ X (eSec D.toPre.P.A))
      (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rig (k * (N - 1))))
    (uR : LB.Gen (LB.LinComb D.toPre.P.L (rosatiφ D.toPre.P.A (oa.onB.act (star a)) (oa.onB.act a)) rosatiε))
    (huR : uR.IsGen)
    (huR0 : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ uR (zero2 D.toPre.P.A)) (LB.oneGen D.toPre.P.L))
    (F : Fam D.toPre (FractionRing V) k) (F'' : Fam D.toPre (FractionRing V) (k * N))
    (hPA : PullAl D (FractionRing V) oa a k N F F'') (lam : V)
    (f : ∀ α : D.toPre.X, D.toPre.SecB k α) (f'' : ∀ α : D.toPre.X, D.toPre.SecB (k * N) α)
    (hf : ∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α) (DegPre.famε k) (F.s α)
      (D.toPre.famφB α) (DegPre.famε k) (f α) (DegPre.prB D.toPre (FractionRing V)).left
      (scal (DegPre.BF D.toPre (FractionRing V)).hom lam))
    (hf'' : ∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α) (DegPre.famε (k * N)) (F''.s α)
      (D.toPre.famφB α) (DegPre.famε (k * N)) (f'' α) (DegPre.prB D.toPre (FractionRing V)).left
      (scal (DegPre.BF D.toPre (FractionRing V)).hom lam)) :
    (∀ χ, ∃ u : LB.Gen (LB.LinComb D.toPre.P.L
        (Sum.elim (D.toPre.famφB (star a • χ)) (fun i => (oa.onB.act a).left ≫ D.toPre.famφB χ i)) (pullε k N)),
      u.IsGen ∧
      LB.Gen.Corr D.toPre.P.L _ _ _ _ u (LB.mulGen D.toPre.P.L _ _ _ _ X
        (LB.pullGen D.toPre.P.L _ _ uR (lift (toUnit D.toPre.P.A ≫ D.toPre.c χ) (𝟙 D.toPre.P.A)).left)) ∧
      GeneratorPullback.SecRel D.toPre.P.L (D.toPre.famφB (star a • χ)) (DegPre.famε (k * N))
        (f'' (star a • χ)) (D.toPre.famφB χ) (DegPre.famε k) (f χ) (oa.onB.act a).left
        (Sum.elim (D.toPre.famφB (star a • χ)) (fun i => (oa.onB.act a).left ≫ D.toPre.famφB χ i)) (pullε k N) u) ∧
    ∀ β, (∀ χ, β ≠ star a • χ) → ∀ j, (f'' β).f j = 0 := by
  classical
  have hL := D.toPre.P.isLB

  have hΛ : ∀ {Z : Scheme.{0}} (r : Z ⟶ (DegPre.BF D.toPre (FractionRing V)).left) (g : (DegPre.BF D.toPre (FractionRing V)).left ⟶ (DegPre.BF D.toPre (FractionRing V)).left),
      g ≫ (DegPre.BF D.toPre (FractionRing V)).hom = (DegPre.BF D.toPre (FractionRing V)).hom → ∀ z : Z,
      gs (r ≫ g) z ⊤ (scal (DegPre.BF D.toPre (FractionRing V)).hom lam) =
        gs r z ⊤ (scal (DegPre.BF D.toPre (FractionRing V)).hom lam) := fun r g hg z => by
    rw [ps_gs_scal (DegPre.BF D.toPre (FractionRing V)).hom (r ≫ g) z lam,
      ps_gs_scal (DegPre.BF D.toPre (FractionRing V)).hom r z lam, Category.assoc, hg]
  have haF : (aF D (FractionRing V) oa a).left ≫ (DegPre.BF D.toPre (FractionRing V)).hom =
      (DegPre.BF D.toPre (FractionRing V)).hom := Over.w _
  have haFB : (aF D (FractionRing V) oa a).left ≫ (DegPre.prB D.toPre (FractionRing V)).left =
      (DegPre.prB D.toPre (FractionRing V)).left ≫ (oa.onB.act a).left := by
    rw [← Over.comp_left, aF_prB, Over.comp_left]

  have hext : ∀ {β : D.toPre.X} {m : ℕ} (s s' : D.toPre.SecB m β),
      (∀ (y : (DegPre.BF D.toPre (FractionRing V)).left) (J : ((DegPre.BF D.toPre (FractionRing V)).left ⟶ D.toPre.P.A.left) → D.toPre.P.L.ι),
        Good D.toPre.P.L y J → sval s (DegPre.prB D.toPre (FractionRing V)).left y J =
          sval s' (DegPre.prB D.toPre (FractionRing V)).left y J) → ∀ j, s.f j = s'.f j := by
    intro β m s s' hs j
    apply hr_prB_app_injective D
    refine fn_ext fun y hy => ?_
    choose I hI using fun ψ : (DegPre.BF D.toPre (FractionRing V)).left ⟶ D.toPre.P.A.left => Geo.Tor.exists_chart hL (ψ y)
    have hIy : Good D.toPre.P.L y I := hI
    have hm : (DegPre.prB D.toPre (FractionRing V)).left y ∈ LB.wchart D.toPre.P.L (D.toPre.famφB β) j := hy
    have m2 := hIy.mem (D.toPre.famφB β) (DegPre.prB D.toPre (FractionRing V)).left
    have e1 := gs_pull (𝟙 _) (DegPre.prB D.toPre (FractionRing V)).left y _ hm (s.f j)
    have e2 := gs_pull (𝟙 _) (DegPre.prB D.toPre (FractionRing V)).left y _ hm (s'.f j)
    rw [Category.id_comp] at e1 e2
    exact e1.trans ((sec_trans s _ y hm m2).trans ((congrArg _ (hs y I hIy)).trans
      ((sec_trans s' _ y hm m2).symm.trans e2.symm)))
  refine ⟨fun χ => ?_, fun β hβ j => ?_⟩
  · obtain ⟨u, hu, vu⟩ := exists_gen hL (hr_form oa a k N χ)
      (LB.mulGen D.toPre.P.L _ _ _ _ X (LB.pullGen D.toPre.P.L _ _ uR
        (lift (toUnit D.toPre.P.A ≫ D.toPre.c χ) (𝟙 D.toPre.P.A)).left))
      (mulGen_isGen _ _ _ _ _ _ _ hX (pullGen_isGen _ _ _ _ huR _))
    refine ⟨u, hu, corr_of_val hL fun y J hJ => vu _ (𝟙 _) y J hJ, ?_⟩
    obtain ⟨uF, huF, hnF, hrelF⟩ := hPA.1 χ
    have hformK : FormEq (fun m => (DegPre.prB D.toPre (FractionRing V)).left ≫
        Sum.elim (D.toPre.famφB (star a • χ)) (fun i => (oa.onB.act a).left ≫ D.toPre.famφB χ i) m) (pullε k N)
        (pullφ D (FractionRing V) oa a χ) (pullε k N) := fun U _ h =>
      Finset.prod_congr rfl fun m _ => by
        rcases m with i | i
        · simp only [Sum.elim_inl, pullφ, GC.famφ_eq]
        · have hm : (aF D (FractionRing V) oa a).left ≫ ((DegPre.prB D.toPre (FractionRing V)).left ≫ D.toPre.famφB χ i) =
              (DegPre.prB D.toPre (FractionRing V)).left ≫ ((oa.onB.act a).left ≫ D.toPre.famφB χ i) := by
            rw [← Category.assoc, haFB, Category.assoc]
          simp only [Sum.elim_inr, pullφ, GC.famφ_eq, hm]
    obtain ⟨u', hu', vu'⟩ := exists_gen hL hformK
      (LB.pullGen D.toPre.P.L _ _ u (DegPre.prB D.toPre (FractionRing V)).left) (pullGen_isGen _ _ _ _ hu _)
    have hliftB : (lift (cPB D (FractionRing V) χ) (DegPre.prB D.toPre (FractionRing V))).left =
        (DegPre.prB D.toPre (FractionRing V)).left ≫ (lift (toUnit D.toPre.P.A ≫ D.toPre.c χ) (𝟙 D.toPre.P.A)).left := by
      rw [← Over.comp_left, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit]
    have huF_eq := gen_unique hL (fst (TF (R := V) (FractionRing V)) D.toPre.P.A).left (DegPre.zF D.toPre (FractionRing V)).left
      GC.zF_fst (surj_appTop D.toPre (FractionRing V) hGF) huF hu' (fun y J hJ => by
        have a1 := val_corr hJ hnF (𝟙 _)
        rw [val_pull hJ, val_pull hJ, Category.id_comp, Category.id_comp] at a1
        rw [a1, vu' _ _ y J hJ, val_pull hJ, vu _ _ y J hJ, val_mul hJ, val_pull hJ]
        have a2 := val_corr hJ (rFac_zero_pf (F := FractionRing V) oa a uR huR huR0 χ) (𝟙 _)
        rw [val_pull hJ, val_one, Category.id_comp] at a2
        unfold rFac at a2
        rw [val_pull hJ, hliftB, ← Category.assoc] at a2
        rw [a2]
        refine Eq.trans ?_ (_root_.mul_one _).symm
        have a3 := val_corr hJ hXn (DegPre.jFR (R := V) (FractionRing V))
        rw [val_pull hJ] at a3
        have a4 : val X ((DegPre.zF D.toPre (FractionRing V)).left ≫ (DegPre.prB D.toPre (FractionRing V)).left) y J =
            val X (DegPre.jFR (R := V) (FractionRing V) ≫ eSec D.toPre.P.A) y J :=
          congrArg (fun r => val X r y J) (GC.zF_prB D.toPre (FractionRing V))
        rw [a4, a3]
        refine (map_pow _ _ _).trans ((congrArg (· ^ _) ?_).trans (map_pow _ _ _).symm)
        show val D.toPre.rigK (jFK (R := V) (FractionRing V)) y J = val D.toPre.rig (DegPre.jFR (R := V) (FractionRing V)) y J
        rw [DegPre.rigK, val_pull hJ, GC.toUnit_TK_left])
    have hcanc : FormEq (Sum.elim (fun i => (oa.onB.act a).left ≫ D.toPre.famφB χ i)
        (Sum.elim (D.toPre.famφB (star a • χ)) (fun i => (oa.onB.act a).left ≫ D.toPre.famφB χ i)))
        (Sum.elim (DegPre.famε k) (pullε k N)) (D.toPre.famφB (star a • χ)) (DegPre.famε (k * N)) := fun U _ h => by
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, pullε, zpow_neg, Finset.prod_inv_distrib]
      rw [mul_left_comm, mul_inv_cancel, _root_.mul_one]
    obtain ⟨S2, hS2⟩ := exists_sec hL hcanc (pullMulSec (f χ) (oa.onB.act a).left u hu)
    have hΛaF : ∀ y : (DegPre.BF D.toPre (FractionRing V)).left,
        gs (aF D (FractionRing V) oa a).left y ⊤ (scal (DegPre.BF D.toPre (FractionRing V)).hom lam) =
        gs (𝟙 _) y ⊤ (scal (DegPre.BF D.toPre (FractionRing V)).hom lam) := fun y => by
      have e := hΛ (𝟙 _) _ haF y
      rwa [Category.id_comp] at e
    have hS : ∀ j, (f'' (star a • χ)).f j = S2.f j := hext _ _ fun y J hJ => by
      have e1 := hr_secScal_sval (hf'' (star a • χ)) (𝟙 _) y hJ
      have e2 := hr_secScal_sval (hf χ) (aF D (FractionRing V) oa a).left y hJ
      have e3 := (secRel_iff hL _ _ _ _ _ _ _ _ _ uF).1 hrelF _ (𝟙 _) y J hJ
      have e4 := hS2 _ (DegPre.prB D.toPre (FractionRing V)).left y J hJ
      rw [sval_pullMulSec _ _ _ hu _ y hJ, ← haFB, e2, hΛaF] at e4
      have e5 := congrArg Units.val (huF_eq _ (𝟙 _) y J hJ)
      have e6 := vu' _ (𝟙 _) y J hJ
      rw [val_pull hJ, Category.id_comp] at e6
      rw [Category.id_comp] at e1 e3
      rw [e1, e3, e4, e5, e6]
      ring
    refine (secRel_iff hL _ _ _ _ _ _ _ _ _ u).2 fun y J hJ => ?_
    have e := hS2 _ (𝟙 _) y J hJ
    rw [sval_pullMulSec _ _ _ hu _ y hJ] at e
    exact (congrArg (gs (𝟙 _) y _) (hS _)).trans e
  · have h0 : ∀ j', ((F''.s β).f j') = 0 := hPA.2 β hβ
    apply hr_prB_app_injective D
    rw [map_zero]
    refine fn_ext fun y hy => ?_
    choose I hI using fun ψ : (DegPre.BF D.toPre (FractionRing V)).left ⟶ D.toPre.P.A.left => Geo.Tor.exists_chart hL (ψ y)
    have hIy : Good D.toPre.P.L y I := hI
    have hm : (DegPre.prB D.toPre (FractionRing V)).left y ∈ LB.wchart D.toPre.P.L (D.toPre.famφB β) j := hy
    have m2 := hIy.mem (D.toPre.famφB β) (DegPre.prB D.toPre (FractionRing V)).left
    have e1 := gs_pull (𝟙 _) (DegPre.prB D.toPre (FractionRing V)).left y _ hm ((f'' β).f j)
    rw [Category.id_comp] at e1
    have e := hr_secScal_sval (hf'' β) (𝟙 _) y hIy
    rw [Category.id_comp] at e
    have hz : sval (F''.s β) (𝟙 _) y I = 0 :=
      (congrArg (gs (𝟙 _) y _) (h0 _)).trans (hr_gs_zero _ _ _)
    refine e1.trans ((sec_trans (f'' β) _ y hm m2).trans ?_)
    show _ * sval (f'' β) (DegPre.prB D.toPre (FractionRing V)).left y I = _
    rw [e, hz, mul_zero, mul_zero]
    exact (hr_gs_zero _ _ _).symm
end ReciprocityTheory.ChartRestriction.G.DVR
