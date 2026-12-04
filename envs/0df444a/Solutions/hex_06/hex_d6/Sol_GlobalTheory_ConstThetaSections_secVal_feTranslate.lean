-- Prove2me | solution 1 for GlobalTheory.ConstThetaSections.secVal_feTranslate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:04.557281+00:00
-- url     : https://prove2.me/submissions/aeadac03-7c9d-45eb-8eac-37adb06e4bca

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_ConstThetaSections_val_eq_stU
import Theorems.hex_9d.hex_f9.Thm_GlobalTheory_ConstThetaSections_th_eq
import Theorems.hex_ee.hex_cd.Thm_GlobalTheory_ConstThetaSections_cubN_eq
import Theorems.hex_40.hex_f2.Thm_GlobalTheory_ConstThetaSections_jFK_jK
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_ConstFam_sval_feTranslate
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_ConstFam_val_feGen
import Theorems.hex_36.hex_ae.Thm_GlobalTheory_ConstFam_val_tau
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_79.hex_74.Thm_GlobalTheory_FrameValue_genVal_ne_zero
import Theorems.hex_3c.hex_52.Thm_GlobalTheory_FrameValue_genVal_rig
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_e0.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_nsmul
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ConstThetaSections
open FrameValue TwistedTheta ConstFam SymmetricSemicharacter CubeValues ReciprocityTheory.ChartRestriction.G.DVR
variable {D : Out.DegPre ℂ} {g : ℕ} {u : HolUnif D.P.A D.P.L g} {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
namespace GlobalTheory.ConstThetaSections
theorem _root_.solution (h : u.IsAH Hm χ) (hr : u.IsRig D.rig) (j : ℕ) {α mu : D.X} {ca cm : Fin g → ℂ}
    (ha : u.ex ca = D.c α) (hm : u.ex cm = D.c mu) {pa pm ps : ℂˣ}
    (ea : genVal u D.P.isLB (D.psi α) (Out.jFK (R := ℂ) ℂ) (fun _ => ca) = pa)
    (em : genVal u D.P.isLB (D.psi mu) (Out.jFK (R := ℂ) ℂ) (fun _ => cm) = pm)
    (es : genVal u D.P.isLB (D.psi (mu + α)) (Out.jFK (R := ℂ) ℂ) (fun _ => cm + ca) = ps)
    (s : SecBMod D j α) (z : Fin g → ℂ) :
    secVal u D.P.isLB (feTranslate D j mu α s) (u.ex z).left ![z, z + (ca + j • cm), ca + j • cm, 0] =
      secVal u D.P.isLB s (u.ex (z + cm)).left ![z + cm, z + cm + ca, ca, 0] * (pm ^ j * (ps * pm⁻¹ * pa⁻¹) : ℂˣ) := by
  have hL := D.P.isLB
  have hJ := good_chartAt hL
  have cp : ∀ x, cP D (𝟙_ (Over (Sp ℂ))) x = D.c x := fun x => by
    rw [cP, Subsingleton.elim (toUnit (𝟙_ (Over (Sp ℂ)))) (𝟙 _), Category.id_comp]
  have hc : u.ex (ca + j • cm) = D.c (α + j • mu) := by
    rw [u.ex_add, ex_nsmul, ha, hm, ← cp, ← cp, ← cp, cPoint_add, cPoint_nsmul]
  have hs : u.ex (cm + ca) = D.c (mu + α) := by rw [u.ex_add, ha, hm, ← cp, ← cp, ← cp, cPoint_add]
  have tr : (u.ex z).left ≫ (trB D mu).left = (u.ex (z + cm)).left :=
    congrArg (fun m : 𝟙_ (Over (Sp ℂ)) ⟶ D.P.A => m.left) (show u.ex z ≫ trB D mu = u.ex (z + cm) by
      rw [MonObj.comp_mul, Category.comp_id, comp_cP, cp, u.ex_add, hm])
  have hz : IsLift u (Sum.elim (D.famφB (α + j • mu)) (fun i => (trB D mu).left ≫ D.famφB α i)) (u.ex z).left
      (Sum.elim ![z, z + (ca + j • cm), ca + j • cm, 0] ![z + cm, z + cm + ca, ca, 0]) := by
    rintro (k | k)
    · exact isLift_fam hc z k
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) tr).trans (isLift_fam ha (z + cm) k))
  have e := sval_feTranslate D j mu α s (u.ex z).left hJ
  rw [tr] at e
  refine (secVal_eq_mul hL e (isLift_fam hc z) (isLift_fam ha (z + cm)) hz fun f => ?_).trans (congrArg _ ?_)
  · simp only [Out.DegPre.deltaε, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, zpow_neg,
      Finset.prod_inv_distrib]
    rw [_root_.mul_left_comm, mul_inv_cancel, _root_.mul_one]
  have lp : ∀ x c, u.ex c = D.c x → IsLift u (fun _ : PUnit => Out.ptK (D.c x)) (Out.jFK (R := ℂ) ℂ) (fun _ => c) :=
    fun x c hx _ => by
      show Out.jFK (R := ℂ) ℂ ≫ Out.jK ℂ ≫ (D.c x).left = _
      rw [← Category.assoc, jFK_jK, hx]; exact Category.id_comp _
  have va := val_eq_stU hL _ (lp _ _ ha) ea
  have vm := val_eq_stU hL _ (lp _ _ hm) em
  have vs := val_eq_stU hL _ (lp _ _ hs) es
  have vr : val D.rigK (Out.jFK (R := ℂ) ℂ) pt (chartAt hL) = stU (frU u hL 0) := by
    refine (val_pull hJ _ _ _).trans ((congrArg (fun q => val (L := D.P.L) D.rig q pt (chartAt hL)) jFK_jK).trans ?_)
    refine (val_eq_stU hL D.rig (z := fun _ => 0) (fun _ => ?_) (c := 1) (genVal_rig hL hr)).trans ?_
    · rw [ex_zero, Hom.one_def]; simp [eSec]
    · simp
  let κ : 𝟙_ (Over (Sp ℂ)) ⟶ Out.TK ℂ := Over.homMk (Out.jFK (R := ℂ) ℂ) jFK_jK
  have v := val_feGen D j mu α (u.ex z) κ hJ
  rw [(cp α).trans ha.symm, (cp mu).trans hm.symm, cubN_eq h, th_eq h, val_tau D _ hJ, show κ.left = Out.jFK (R := ℂ) ℂ from rfl] at v
  erw [va, vm, vs, vr] at v
  obtain ⟨G, hG⟩ : IsUnit (genVal u hL (feGen D j mu α) _ _) := (genVal_ne_zero hL _ hz).isUnit
  have v' := val_eq_stU hL (feGen D j mu α) hz hG.symm
  simp only [← map_inv, ← map_pow, ← map_mul] at v
  have w := Units.map_injective (f := toStalk.toMonoidHom) toStalk.injective (v'.symm.trans v)
  refine hG.symm.trans (congrArg Units.val ?_)
  simp only [Out.DegPre.deltaε, Out.DegPre.famε, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_four,
    Matrix.cons_val, Fintype.prod_unique] at w
  rw [add_comm (ca + j • cm) z, add_comm cm z, show ca + z + cm = z + cm + ca by abel, add_comm cm ca] at w
  apply Additive.ofMul.injective
  have w' := congrArg Additive.ofMul w
  simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow] at w' ⊢
  linear_combination (norm := module) w'
end GlobalTheory.ConstThetaSections
