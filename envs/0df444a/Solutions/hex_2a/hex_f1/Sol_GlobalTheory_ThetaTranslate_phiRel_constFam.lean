-- Prove2me | solution 1 for GlobalTheory.ThetaTranslate.phiRel_constFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:02.419496+00:00
-- url     : https://prove2.me/submissions/ac98fc86-7e5b-485e-9d42-7442667ed4ac

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_83.hex_f0.Thm_GlobalTheory_ThetaTranslate_exists_down
import Theorems.hex_54.hex_94.Thm_GlobalTheory_ThetaTranslate_phi_alg
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val
import Theorems.hex_70.hex_89.Thm_GlobalTheory_ConstFam_constFam_off
import Theorems.hex_16.hex_ae.Thm_GlobalTheory_ConstFam_constFam_self
import Theorems.hex_40.hex_90.Thm_GlobalTheory_ConstFam_eq_constFam
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_ConstFam_exists_gen_through
import Theorems.hex_50.hex_db.Thm_GlobalTheory_ConstFam_gen_unique_scal
import Theorems.hex_03.hex_33.Thm_GlobalTheory_ConstFam_secThrough_pullF
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_ConstFam_sval_resF
import Theorems.hex_7d.hex_6f.Thm_GlobalTheory_ConstFam_toStk_eq
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
import Theorems.hex_07.hex_f5.Thm_P2M_GlobalTheory_FieldBaseChange_sval_zero__c17798940263
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_b0.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_phi
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_cd.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_fam
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_29.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_surj_appTop
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_52.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_gt
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTranslate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k} {a : ArcIn D l β k b}
  {P : DegData (PowerSeries k) (Ideal.span {PowerSeries.X})} [Module (𝓞 E) P.toPre.X]
  {oP : letI := H.starRing; P.toPre.OAct (𝓞 E)} {φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left}
  {he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A}
  {w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)} {e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X} (hW : WitData a P oP φ he w e)
  {F : Type} [Field F] [Algebra (FractionRing (PowerSeries k)) F]
  {k₀ : Type} [Field k₀] [Algebra (FractionRing k) k₀] {f : k₀ →+* F} (hG : GlobalFnsSt) {j : ℕ} (hj : 1 ≤ j)
  {q₀ : QkPt a.D₀ k₀ j} {p : QkPt P.toPre F j}
  {v₀ : LB.Gen (LB.LinComb a.D₀.P.L (DegPre.lineφ a.D₀ k₀ q₀.g.b) (DegPre.lineε j))}
  {v : LB.Gen (LB.LinComb P.toPre.P.L (DegPre.lineφ P.toPre F p.g.b) (DegPre.lineε j))}
namespace GlobalTheory.ThetaTranslate
theorem _root_.solution (hy : p.y = e q₀.y) (hm : p.g.b.left ≫ φ = spMap f ≫ q₀.g.b.left) (hv₀ : v₀.IsGen)
    (hv : v.IsGen) {κ ξ : Fˣ} (hκ : GenRel (F := F) w v (LB.pullGen _ _ _ v₀ (spMap f)) κ) {α : a.D₀.X}
    (hξ : ∀ (y : Sp F) J₀ J, Good a.D₀.P.L y J₀ → Good P.toPre.P.L y J →
      (∏ i, wVal w y J₀ J (DegPre.gtφ P.toPre F p.g.b (e α) i) ^ DegPre.gtε i) * vS (p.g.s (e α)) y J =
        ArcTransport.unitStk y ξ * val (L := a.D₀.P.L) (q₀.g.s α) (spMap f) y J₀)
    {s₀ : SecBMod a.D₀ j α} {t₀ : SecBMod a.D₀ j (α + q₀.y)} (h₀ : IsPhiTranslate a.D₀ k₀ j q₀ v₀ α s₀ t₀) :
    PhiRel P.toPre F j p v (constFam hW F hG hj α s₀) (((κ * ξ : Fˣ) : F) • constFam hW F hG hj (α + q₀.y) t₀) := by
  obtain ⟨h, h₁, h₂, h₃⟩ := exists_down hW hm
  have hi : e α + p.y = e (α + q₀.y) := by rw [map_add, hy]
  have fam : ∀ χ i, DegPre.famφ P.toPre F (e χ) i ≫ φ = h ≫ DegPre.famφ a.D₀ k₀ χ i := fun χ i => by
    rw [famφ_comp hW, GC.famφ_eq, ← h₁, Category.assoc]
  have hψ : ∀ i, DegPre.phiφ P.toPre F p.y (e α) p.g.b i ≫ φ = h ≫ DegPre.phiφ a.D₀ k₀ q₀.y α q₀.g.b i := by
    rintro (i | i)
    · show DegPre.famφ P.toPre F (e α + p.y) i ≫ φ = _
      rw [hi]; exact fam _ i
    · show ((DegPre.trPt P.toPre F p.g.b).left ≫ DegPre.famφ P.toPre F (e α) i) ≫ φ = h ≫ _ ≫ _
      rw [Category.assoc, fam, ← Category.assoc, ← h₂, Category.assoc]
  obtain ⟨⟨u₀, hu₀, hc₀⟩, -⟩ := gen_phi hG q₀ v₀ hv₀ α
  obtain ⟨⟨u, hu, hc⟩, -⟩ := gen_phi hG p v hv (e α)
  obtain ⟨u', hu', hval⟩ := exists_gen_through hW.2.1 a.D₀.P.isLB P.toPre.P.isLB hψ u₀ hu₀
  have z₁ : DegPre.zF P.toPre F ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  have z₂ : DegPre.zF P.toPre F ≫ DegPre.prB P.toPre F = 1 := lift_snd _ _
  have scal := gen_unique_scal P.toPre.P.isLB (strF P.toPre F) (DegPre.zF P.toPre F).left
    (congrArg (fun q => q.left) z₁) (surj_appTop P.toPre F hG) hu hu'
    ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom ((κ * ξ : Fˣ) : F)) (fun y J hJ => by
    obtain ⟨J₀, hJ₀⟩ := exists_good' a.D₀.P.isLB y
    have v₁ := hval _ (DegPre.zF P.toPre F).left y J₀ J hJ₀ hJ
    rw [h₃] at v₁
    replace v₁ := ((val_pull hJ₀ u₀ _ (spMap f)).symm.trans ((val_corr hJ₀ hc₀ (spMap f)).trans
      (val_mul hJ₀ _ _ _))).symm.trans v₁
    have p₁ := prod_fam P.toPre F (DegPre.zF P.toPre F) (e α + p.y) j (wVal w y J₀ J)
    have p₂ := prod_fam P.toPre F (DegPre.zF P.toPre F ≫ DegPre.trPt P.toPre F p.g.b) (e α) j (wVal w y J₀ J)
    have p₃ : (DegPre.zF P.toPre F ≫ DegPre.trPt P.toPre F p.g.b) ≫ DegPre.prB P.toPre F = p.g.b := by
      rw [Category.assoc, tr_pr, MonObj.comp_mul, z₂, ← Category.assoc, z₁, Category.id_comp, _root_.one_mul]
    rw [z₂, _root_.mul_one] at p₁
    rw [p₃] at p₂
    simp only [Over.comp_left, Category.assoc] at p₂
    have p₄ := prod_sum₂ (K := Fin 4) (K' := Fin 4) (fun i => wVal w y J₀ J ((DegPre.zF P.toPre F).left ≫
      DegPre.phiφ P.toPre F p.y (e α) p.g.b i) ^ DegPre.deltaε j i) p₁ (prod_neg _ _ p₂)
    replace v₁ := v₁.trans (congrArg (· * _) p₄)
    have v₂ := val_corr hJ hc (𝟙 _)
    rw [val_pull hJ, Category.id_comp, val_mul hJ] at v₂
    have q₁ := (congrArg (· * _) (prod_gt p.g.b (e α) (wVal w y J₀ J))).symm.trans (hξ y J₀ J hJ₀ hJ)
    have q₂ := ((ArcTransport.genRel_val ((isGen_iff w).1 hW.2.1) a.D₀.P.isLB P.toPre.P.isLB hv
      (pullGen_isGen _ _ _ _ hv₀ _) _).1 hκ).2 y J₀ J hJ₀ hJ
    rw [Fin.prod_univ_two] at q₂
    replace q₂ := q₂.trans (congrArg (_ * ·) ((val_pull hJ₀ v₀ (spMap f) (𝟙 _)).trans
      (congrArg (fun r => val (L := a.D₀.P.L) v₀ r y J₀) (Category.id_comp _))))
    have key := phi_alg j v₁ v₂ q₁ q₂
    rw [← map_mul] at key
    exact (congrArg Units.val key).trans ((Units.val_mul _ _).trans (congrArg (· * _) (toStk_eq y _))))
  obtain ⟨t, ht⟩ := exists_phi hG p v hv P.tau_bimult (constFam hW F hG hj α s₀)
  have hrel := (phiRel_iff hG p v hv _ _).2 ht
  have comp : famComp P.toPre F j (e (α + q₀.y)) t = ((κ * ξ : Fˣ) : F) • pullF hW F j (α + q₀.y) t₀ := by
    refine sec_ext' P.toPre.P.isLB fun y J hJ => ?_
    obtain ⟨J₀, hJ₀⟩ := exists_good' a.D₀.P.isLB y
    have key : ∀ χ, e α + p.y = χ → sval (t.s χ) (𝟙 _) y J =
        sval ((constFam hW F hG hj α s₀).s (e α)) (𝟙 _ ≫ (DegPre.trPt P.toPre F p.g.b).left) y J *
          (val u (𝟙 _) y J).val := by
      rintro _ rfl
      exact (secRel_iff P.toPre.P.isLB _ _ _ _ _ _ _ _ _ u).1 (hrel _ u hu hc) _ _ y J hJ
    refine (key _ hi).trans (Eq.trans ?_ (sval_smul' hJ _ _ _).symm)
    rw [show (constFam hW F hG hj α s₀).s (e α) = pullF hW F j α s₀ from constFam_self hW F hG hj α s₀,
      scal _ _ y J hJ, mul_left_comm]
    refine congrArg _ ?_
    have a₁ := (secThrough_pullF hW F j (α + q₀.y) t₀).sval (famφ_comp hW F _) (𝟙 _) hJ₀ hJ
    have a₂ := (secThrough_pullF hW F j α s₀).sval (famφ_comp hW F _)
      (𝟙 _ ≫ (DegPre.trPt P.toPre F p.g.b).left) hJ₀ hJ
    have a₃ := hval _ (𝟙 _) y J₀ J hJ₀ hJ
    have a₄ := (secRel_iff a.D₀.P.isLB _ _ _ _ _ _ _ _ _ u₀).1 (h₀ u₀ hu₀ hc₀) _ (𝟙 _ ≫ h) y J₀ hJ₀
    have b₁ : (𝟙 _ ≫ h) ≫ (DegPre.prB a.D₀ k₀).left = 𝟙 _ ≫ (DegPre.prB P.toPre F).left ≫ φ := by
      rw [Category.assoc, h₁]
    have b₂ : ((𝟙 _ ≫ h) ≫ (DegPre.trPt a.D₀ k₀ q₀.g.b).left) ≫ (DegPre.prB a.D₀ k₀).left =
        (𝟙 _ ≫ (DegPre.trPt P.toPre F p.g.b).left) ≫ (DegPre.prB P.toPre F).left ≫ φ := by
      rw [Category.id_comp, Category.id_comp, h₂, Category.assoc, h₁]
    rw [sval_resF _ _ _ _ hJ₀, sval_resF _ _ _ _ hJ₀, b₁, b₂] at a₄
    have a₅ := prod_sum₂ (K := Fin 4) (K' := Fin 4) (fun i => wVal w y J₀ J (𝟙 _ ≫
      DegPre.phiφ P.toPre F p.y (e α) p.g.b i) ^ DegPre.deltaε j i)
      (c := ∏ i, wVal w y J₀ J (𝟙 _ ≫ DegPre.famφ P.toPre F (e (α + q₀.y)) i) ^ DegPre.famε j i) (by rw [← hi]; rfl)
      (prod_neg _ _ (c := ∏ i, wVal w y J₀ J ((𝟙 _ ≫ (DegPre.trPt P.toPre F p.g.b).left) ≫
        DegPre.famφ P.toPre F (e α) i) ^ DegPre.famε j i) (by simp only [Category.assoc]; rfl))
    rw [a₁, a₂, a₃, a₅] at a₄
    refine (Units.mul_right_inj (∏ i, wVal w y J₀ J (𝟙 _ ≫ DegPre.famφ P.toPre F (e (α + q₀.y)) i) ^
      DegPre.famε j i)).1 (Eq.trans ?_ a₄.symm)
    generalize (∏ i, wVal w y J₀ J ((𝟙 _ ≫ (DegPre.trPt P.toPre F p.g.b).left) ≫
        DegPre.famφ P.toPre F (e α) i) ^ DegPre.famε j i) = W
    simp only [Units.val_mul]
    linear_combination (-(sval (pullF hW F j α s₀) (𝟙 _ ≫ (DegPre.trPt P.toPre F p.g.b).left) y J *
      (val u' (𝟙 _) y J).val * (∏ i, wVal w y J₀ J (𝟙 _ ≫ DegPre.famφ P.toPre F (e (α + q₀.y)) i) ^
      DegPre.famε j i).val)) * W.mul_inv
  have off : ∀ χ, (∀ mu, e (α + q₀.y) + j • mu ≠ χ) → famComp P.toPre F j χ t = 0 := fun χ hχ => by
    refine sec_ext' P.toPre.P.isLB fun y J hJ => ?_
    have z := constFam_off hW F hG hj α s₀ (χ - p.y) fun mu hmu => hχ mu (by
      rw [← hi, add_right_comm, hmu, sub_add_cancel])
    refine (ht (χ - p.y) χ (sub_add_cancel _ _) _ (𝟙 _) y J hJ).trans (Eq.trans ?_ (sval_zero' hJ _).symm)
    rw [show (constFam hW F hG hj α s₀).s (χ - p.y) = (0 : SecFMod P.toPre F j _) from z, sval_zero' hJ,
      MulZeroClass.zero_mul]
  have fin := eq_constFam hW F hG hj (s := (((κ * ξ : Fˣ)⁻¹ : Fˣ) : F) • t) (s₀ := t₀)
    (by rw [map_smul, comp, smul_smul, Units.inv_mul, one_smul]) (fun χ hχ => by rw [map_smul, off χ hχ, smul_zero])
  rw [← fin, smul_smul, Units.mul_inv, one_smul]
  exact hrel
end GlobalTheory.ThetaTranslate
