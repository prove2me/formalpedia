-- Prove2me | Definitions.hex_03.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticTorusPointBaseEqHolUnifEx
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticTorusPointBaseEqHolUnifEx
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:35.848911+00:00
-- url     : https://prove2.me/theorems/037e71b6-867e-5a36-b1f3-88eae7ad5d14
-- title:
--   Analytic Torus Point Base Eq Hol Unif Ex
-- statement:
--   Definitions and structural lemmas for Analytic Torus Point Base Eq Hol Unif Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AnalyticTorusPointBaseEqHolUnifEx.lean

import Mathlib
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRingHomLift
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ba.hex_27.Thm_GlobalTheory_AnArc_ah_add
import Theorems.hex_e3.hex_77.Thm_GlobalTheory_AnArc_ah_ne_zero
import Theorems.hex_88.hex_da.Thm_GlobalTheory_AnArc_e_neg_div
import Theorems.hex_1b.hex_6e.Thm_GlobalTheory_ArcModel_genVal_tau
import Theorems.hex_fd.hex_b4.Thm_GlobalTheory_ArcModel_isLift_tau
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_ArcModel_jFK_comp_point
import Theorems.hex_41.hex_6a.Thm_GlobalTheory_ArcModel_jFK_comp_toUnit
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_45.hex_de.Thm_GlobalTheory_ArcPull_psi_val
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_13.hex_01.Thm_GlobalTheory_FrameValue_IsLift_le_iff
import Theorems.hex_6b.hex_72.Thm_GlobalTheory_FrameValue_ahFactor_zero
import Theorems.hex_3a.hex_f4.Thm_GlobalTheory_FrameValue_genVal_add_period
import Theorems.hex_29.hex_7b.Thm_GlobalTheory_FrameValue_genVal_corr
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_FrameValue_genVal_cube_of_face
import Theorems.hex_68.hex_03.Thm_GlobalTheory_FrameValue_genVal_inv
import Theorems.hex_c7.hex_c6.Thm_GlobalTheory_FrameValue_genVal_mul
import Theorems.hex_79.hex_74.Thm_GlobalTheory_FrameValue_genVal_ne_zero
import Theorems.hex_46.hex_39.Thm_GlobalTheory_FrameValue_genVal_one
import Theorems.hex_46.hex_1d.Thm_GlobalTheory_FrameValue_genVal_pull
import Theorems.hex_3c.hex_52.Thm_GlobalTheory_FrameValue_genVal_rig
import Theorems.hex_df.hex_de.Thm_GlobalTheory_FrameValue_genVal_rosati
import Theorems.hex_02.hex_77.Thm_GlobalTheory_FrameValue_isLift_cube
import Theorems.hex_24.hex_3e.Thm_GlobalTheory_FrameValue_isLift_rosati
import Theorems.hex_cc.hex_90.Thm_GlobalTheory_FrameValue_prod_thK
import Theorems.hex_dc.hex_a9.Thm_GlobalTheory_FrameValue_sum_three
import Theorems.hex_f5.hex_2a.Thm_GlobalTheory_GtDict_ex_zero
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e9.hex_26.Thm_GlobalTheory_TorusExtChar_corr_of_genVal
import Theorems.hex_c1.hex_17.Thm_GlobalTheory_TorusExtChar_exists_genVal
import Theorems.hex_26.hex_04.Thm_GlobalTheory_TorusExtChar_points_eq_characters
import Theorems.hex_42.hex_f4.Thm_GlobalTheory_TorusExt_gt_ext
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_f1.hex_43.Thm_GlobalTheory_jFK_comp_jK_complex
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ce.hex_ce.Thm_GlobalTheory_toUnit_TF_comp_left
import Theorems.hex_f0.hex_c2.Thm_P2M_GlobalTheory_FrameValue_valAt__gen_b257caf834b5
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_19.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_psi_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_bf.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_66.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isZero_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcOfModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open FrameValue ToricDict
open scoped CategoryTheory.Obj
theorem genVal_mul_of {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} {u : HolUnif A L g} {hL : L.IsLB}
    {Y : Scheme.{0}} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ A.left)} {ε : K → ℤ}
    {φ' : K' → (Y ⟶ A.left)} {ε' : K' → ℤ} {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L φ' ε')}
    {y : Sp ℂ ⟶ Y} {z : K → Fin g → ℂ} {z' : K' → Fin g → ℂ} {p q : ℂ} (h : genVal u hL t y z = p)
    (h' : genVal u hL t' y z' = q) : genVal u hL (LB.mulGen L φ ε φ' ε' t t') y (Sum.elim z z') = p * q :=
  (genVal_mul hL t t' y _).trans (congrArg₂ (· * ·) h h')
theorem genVal_inv_of {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} {u : HolUnif A L g} {hL : L.IsLB}
    {Y : Scheme.{0}} {K : Type} [Fintype K] {φ : K → (Y ⟶ A.left)} {ε : K → ℤ} {t : LB.Gen (LB.LinComb L φ ε)}
    {y : Sp ℂ ⟶ Y} {z : K → Fin g → ℂ} {p : ℂ} (h : genVal u hL t y z = p) :
    genVal u hL (LB.invGen L φ ε t) y z = p⁻¹ :=
  (genVal_inv hL t y _).trans (congrArg (·⁻¹) h)
theorem genVal_pull_of {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} {u : HolUnif A L g} {hL : L.IsLB}
    {Y Y' : Scheme.{0}} {K : Type} [Fintype K] {φ : K → (Y ⟶ A.left)} {ε : K → ℤ} {t : LB.Gen (LB.LinComb L φ ε)}
    {f : Y' ⟶ Y} {y : Sp ℂ ⟶ Y'} {y' : Sp ℂ ⟶ Y} (e : y ≫ f = y') {z : K → Fin g → ℂ} {p : ℂ}
    (h : genVal u hL t y' z = p) : genVal u hL (LB.pullGen L φ ε t f) y z = p :=
  (genVal_pull hL t f y z).trans (e ▸ h)
theorem ex_zero {B : Over (Sp ℂ)} [GrpObj B] {L : LB B.left} {g : ℕ} (u : HolUnif B L g) : u.ex 0 = η[B] := by
  rw [(u.ker 0).2 (zero_mem _), Hom.one_def, toUnit_unit, Category.id_comp]
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
section Points
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O} {D : Out.DegPre ℂ} [Module O D.X] {ε : A.X ≃ₗ[O] D.X}
  {u : HolUnif D.P.A D.P.L A.gB} (lam : u.Λ = A.abelian₂) (ah : u.IsAH A.Hm fun l => A.chi ⟨l, lam.le l.2⟩)
  (rig : u.IsRig D.rig) (hct : ∀ x, u.ex (A.ct x) = D.c (ε x))
  (hψ : ∀ x, genVal u D.P.isLB (D.psi (ε x)) (Out.jFK (R := ℂ) ℂ) (fun _ => A.ct x) = A.psi x)
  {ex0 : A.V → Out.GtPtF D ℂ} (hxb : ∀ v, (show Sp ℂ ⟶ _ from (ex0 v).b.left) = (u.ex v.2).left)
  (hxs : ∀ v x, genVal u D.P.isLB ((ex0 v).s (ε x)) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ))
    ![A.ct x + v.2, A.ct x, v.2, 0] = eTwoPi (v.1 x))
include hxb in

theorem analyticTorusPoint_base_eq_holUnif_ex (v : A.V) : (ex0 v).b = toUnit _ ≫ u.ex v.2 := by
  exact Over.OverMorphism.ext ((hxb v).trans (toUnit_TF_comp_left _).symm)
include hct hxb in

theorem is_lift_exponential_zero (v : A.V) (x : A.X) :
    IsLift u (Out.DegPre.gtφ D ℂ (ex0 v).b (ε x)) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ))
      ![A.ct x + v.2, A.ct x, v.2, 0] := fun k => by
  refine (Category.id_comp _).trans ?_
  fin_cases k
  · refine Eq.trans ?_ (toUnit_TF_comp_left _)
    change (toUnit _ ≫ D.c (ε x) * (ex0 v).b).left = (toUnit _ ≫ u.ex (A.ct x + v.2)).left
    rw [analyticTorusPoint_base_eq_holUnif_ex hxb, u.ex_add, MonObj.comp_mul, hct]
  · exact (toUnit_TF_comp_left _).trans (congrArg (·.left) (hct x).symm)
  · exact hxb v
  · exact (toUnit_TF_comp_left _).trans (congrArg (·.left) (ex_zero u).symm)
include lam ah hct hxb hxs in

theorem genVal_shift (v : A.V) (z : Fin A.gB → ℂ) (m : A.abelian₂) (hv : v.2 = z + m) (x : A.X) :
    IsLift u (Out.DegPre.gtφ D ℂ (ex0 v).b (ε x)) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ))
      ![A.ct x + z, A.ct x, z, 0] ∧
    genVal u D.P.isLB ((ex0 v).s (ε x)) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ![A.ct x + z, A.ct x, z, 0] =
      eTwoPi (v.1 x + A.H (A.ct x) m / (2 * Complex.I)) := by
  let m' : u.Λ := ⟨m, lam.ge m.2⟩
  have e₂ : ![A.ct x + v.2, A.ct x, v.2, 0] = fun k => ![A.ct x + z, A.ct x, z, 0] k +
      ((![m', 0, m', 0] : Fin 4 → u.Λ) k : Fin A.gB → ℂ) := by
    funext k
    fin_cases k <;> simp [m', hv, add_assoc]
  have hz : IsLift u (Out.DegPre.gtφ D ℂ (ex0 v).b (ε x)) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ))
      ![A.ct x + z, A.ct x, z, 0] := fun k => by
    refine (is_lift_exponential_zero hct hxb v x k).trans ?_
    rw [e₂]
    beta_reduce
    rw [u.ex_add, (u.ker _).2 (Subtype.prop _), _root_.mul_one]
  refine ⟨hz, ?_⟩
  have h := hxs v x
  rw [e₂] at h
  have h' := (genVal_add_period D.P.isLB ah _ hz _).symm.trans h
  simp only [Fin.prod_univ_four, Out.DegPre.gtε, Matrix.cons_val, ahFactor_zero D.P.isLB ah] at h'
  change A.ah m (A.ct x + z) ^ (-1 : ℤ) * _ * A.ah m z ^ (1 : ℤ) * _ * _ = _ at h'
  have n := A.ah_ne_zero m z
  have e₃ : eTwoPi (A.H (A.ct x) m / (2 * Complex.I)) = Complex.exp (Real.pi * A.H (A.ct x) m) := by
    have := AnArc.e_neg_div (-A.H (A.ct x) m)
    simpa [neg_div] using this
  rw [add_comm (A.ct x) z, AnArc.ah_add] at h'
  rw [AnArc.e_add, e₃, ← h', add_comm (A.ct x) z]
  simp
  field_simp
  rfl
include lam ah hct hxb hxs in

theorem isZero_iff (v : A.V) : (ex0 v).IsZero ↔ ∃ la : A.La, la.y = 0 ∧ v = A.P0 la := by
  constructor
  · rintro ⟨hb, hs⟩
    have h0 : u.ex v.2 = 1 := Over.OverMorphism.ext ((hxb v).symm.trans ((congrArg (·.left) hb).trans
      ((toUnit_TF_comp_left _).trans (by rw [Hom.one_def, toUnit_unit, Category.id_comp]))))
    let m : A.abelian₂ := ⟨v.2, lam.le ((u.ker _).1 h0)⟩
    let w : A.V := v - A.P0 (AnArc.La.mk 0 0 m)
    obtain ⟨n, hn⟩ := (expChar_eq_one_iff w.1).1 (MonoidHom.ext fun x => Units.ext (by
      obtain ⟨hz, h⟩ := genVal_shift lam ah hct hxb hxs v 0 m (zero_add _).symm x.toAdd
      have := genVal_corr D.P.isLB (hs _) hz (z' := PEmpty.elim) (fun k => k.elim)
        (fun f => by simp [Fin.prod_univ_four, Out.DegPre.gtε])
      have e := h.symm.trans (this.trans (genVal_one (u := u) _ _ _))
      change eTwoPi (w.1 x.toAdd) = 1
      simpa [w] using e))
    refine ⟨AnArc.La.mk 0 n m, rfl, Prod.ext (AddMonoidHom.ext fun x => ?_) (by simp [m])⟩
    have := hn x
    simp [w] at this
    simp [← this]
  · rintro ⟨la, hy, rfl⟩
    have hv : (A.P0 la).2 = 0 + la.l := by simp [hy]
    refine ⟨by rw [analyticTorusPoint_base_eq_holUnif_ex hxb, hv, zero_add, (u.ker _).2 (lam.ge la.l.2), Hom.one_def, toUnit_unit, Category.id_comp], fun x => ?_⟩
    obtain ⟨x, rfl⟩ := ε.surjective x
    obtain ⟨hz, h⟩ := genVal_shift lam ah hct hxb hxs _ 0 la.l hv x
    refine TorusExtChar.corr_of_genVal (u := u) D.P.isLB ((ex0 _).isGen _) (fun i j => ?_) hz
      (z' := PEmpty.elim) (fun k => k.elim) (fun f => ?_) ?_
    · exact (map_one _).trans ((_root_.mul_one _).symm.trans (congrArg₂ (· * ·) rfl (map_one _).symm))
    · simp [Fin.prod_univ_four, Out.DegPre.gtε]
    · exact h.trans (Eq.trans (by simp [hy]) (genVal_one (u := u) _ _ _).symm)
include lam ah rig hct hψ hxb hxs in

theorem isIota (la : A.La) : Out.GtPtF.IsIota (ε la.y) (ex0 (A.P0 la)) := by
  refine ⟨by rw [analyticTorusPoint_base_eq_holUnif_ex hxb, AnArc.degeneratingTori_basePeriodMap_snd, u.ex_add, (u.ker _).2 (lam.ge la.l.2), _root_.mul_one, hct], fun x => ?_⟩
  obtain ⟨x, rfl⟩ := ε.surjective x
  obtain ⟨hz, h⟩ := genVal_shift lam ah hct hxb hxs _ _ la.l (A.degeneratingTori_basePeriodMap_snd la) x
  have hc : ∀ y : A.X, 𝟙 (Sp ℂ) ≫ Out.jFK (R := ℂ) ℂ ≫ D.xK (ε y) = (u.ex (A.ct y)).left := fun y => by
    rw [Category.id_comp, hct]
    change Out.jFK (R := ℂ) ℂ ≫ Out.jK ℂ ≫ _ = _
    rw [← Category.assoc, jFK_comp_jK_complex, Category.id_comp]
  refine TorusExtChar.corr_of_genVal (u := u) D.P.isLB ((ex0 _).isGen _) ?_ hz
    (z' := Sum.elim (Sum.elim (Sum.elim (fun _ => A.ct (la.y + x)) (fun _ => A.ct la.y)) (fun _ => A.ct x))
      (fun _ => 0)) ?_ (fun f => ?_) ?_
  · exact DVR.pullGen_isGen _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (D.psi_gen _) (DVR.invGen_isGen _ _ _ _ (D.psi_gen _)))
      (DVR.invGen_isGen _ _ _ _ (D.psi_gen _)))
      (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ D.rig_gen _))) _
  · rintro (((k | k) | k) | k)
    · exact (by rw [map_add]; rfl : _ = 𝟙 (Sp ℂ) ≫ Out.jFK (R := ℂ) ℂ ≫ D.xK (ε (la.y + x))).trans (hc _)
    · exact hc _
    · exact hc _
    · change 𝟙 (Sp ℂ) ≫ Out.jFK (R := ℂ) ℂ ≫ Out.jK ℂ ≫ eSec D.P.A = (u.ex 0).left
      rw [Category.id_comp, ← Category.assoc, jFK_comp_jK_complex, Category.id_comp, ex_zero u]
      rfl
  · simp [Fin.prod_univ_four, Out.DegPre.gtε, Fintype.prod_sum_type, add_comm]
    ac_rfl
  · have h1 := hψ (la.y + x)
    rw [map_add ε] at h1
    have hr := genVal_pull_of (f := (toUnit (Out.TK ℂ)).left) (y := Out.jFK (R := ℂ) ℂ) jFK_comp_jK_complex
      (genVal_rig D.P.isLB rig)
    have h2 := genVal_pull_of (Category.id_comp (Out.jFK (R := ℂ) ℂ)) (genVal_mul_of (genVal_mul_of
      (genVal_mul_of h1 (genVal_inv_of (hψ la.y))) (genVal_inv_of (hψ x))) (genVal_inv_of hr))
    refine h.trans (Eq.trans ?_ h2.symm)
    have n1 := (A.psi la.y).ne_zero
    have n2 := (A.psi x).ne_zero
    simp [A.psi_add, AnArc.e_add]

    field_simp
include ah hct hxb hxs in

theorem isAdd (v v' : A.V) : (ex0 v).IsAdd (ex0 v') (ex0 (v + v')) := by
  refine ⟨by rw [analyticTorusPoint_base_eq_holUnif_ex hxb, analyticTorusPoint_base_eq_holUnif_ex hxb, analyticTorusPoint_base_eq_holUnif_ex hxb, Prod.snd_add, u.ex_add, MonObj.comp_mul]; rfl, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := ε.surjective x
  have hp : 𝟙 (Sp ℂ) ≫ (lift (Out.DegPre.cF D ℂ (ε x)) (lift (ex0 v).b (ex0 v').b)).left =
      (CubeValues.pt3 u ![A.ct x, v.2, v'.2]).left := by
    rw [Category.id_comp, analyticTorusPoint_base_eq_holUnif_ex hxb, analyticTorusPoint_base_eq_holUnif_ex hxb, Out.DegPre.cF, ← hct, ← comp_lift, ← comp_lift]
    exact toUnit_TF_comp_left _
  refine TorusExtChar.corr_of_genVal (u := u) D.P.isLB
    (DVR.mulGen_isGen _ _ _ _ _ _ _ ((ex0 _).isGen _) (DVR.pullGen_isGen _ _ _ _ D.cub.isGen _))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ ((ex0 _).isGen _) ((ex0 _).isGen _))
    (z := Sum.elim ![A.ct x + (v + v').2, A.ct x, (v + v').2, 0] (cubeLift ![A.ct x, v.2, v'.2]))
    (z' := Sum.elim ![A.ct x + v.2, A.ct x, v.2, 0] ![A.ct x + v'.2, A.ct x, v'.2, 0]) ?_ ?_ (fun f => ?_) ?_
  · rintro (k | k)
    · exact is_lift_exponential_zero hct hxb _ x k
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans (isLift_cube u _ k))
  · rintro (k | k)
    · exact is_lift_exponential_zero hct hxb _ x k
    · exact is_lift_exponential_zero hct hxb _ x k
  · erw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    erw [show ∏ I : thK, f (cubeLift ![A.ct x, v.2, v'.2] I) ^ thε I = _ from
      prod_thK fun I => f (∑ a ∈ I, ![A.ct x, v.2, v'.2] a)]
    simp only [sum_three, Finset.sum_singleton, Finset.sum_empty, Matrix.cons_val, Fin.prod_univ_four,
      Out.DegPre.gtε, zpow_neg, zpow_one, Prod.snd_add, add_assoc]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · have h1 := genVal_mul_of (hxs (v + v') x) (genVal_pull_of hp
      (genVal_cube_of_face D.P.isLB ah _ D.cub.isGen (D.cub.face 0) _))
    have h2 := genVal_mul_of (hxs v x) (hxs v' x)
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp [AnArc.e_add]
include ah hct hxb hxs in

theorem analyticTorusPoint_surjective : Function.Surjective ex0 := by
  intro g
  obtain ⟨z, hz⟩ := u.ex_onto (Over.homMk (show Sp ℂ ⟶ _ from g.b.left) ((Over.w g.b).trans jFK_comp_jK_complex))
  have hb : ∀ w : A.X →+ ℂ, (ex0 (w, z)).b = g.b := fun w =>
    Over.OverMorphism.ext ((hxb _).trans (congrArg (·.left) hz))
  have hl : ∀ x, IsLift u (Out.DegPre.gtφ D ℂ g.b (ε x)) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ))
      ![A.ct x + z, A.ct x, z, 0] := fun x => hb 0 ▸ is_lift_exponential_zero hct hxb (0, z) x
  let t : Multiplicative A.X →* ℂˣ := MonoidHom.mk'
    (fun x => Units.mk0 _ (genVal_ne_zero D.P.isLB (g.s (ε x.toAdd)) (hl x.toAdd))) fun x' y' => Units.ext (by
      let x := x'.toAdd
      let y := y'.toAdd
      have hp : 𝟙 (Sp ℂ) ≫ (lift (Out.DegPre.cF D ℂ (ε x)) (lift (Out.DegPre.cF D ℂ (ε y)) g.b)).left =
          (CubeValues.pt3 u ![A.ct x, A.ct y, z]).left := by
        rw [Category.id_comp, ← hb 0, analyticTorusPoint_base_eq_holUnif_ex hxb, Out.DegPre.cF, Out.DegPre.cF, ← hct, ← hct, ← comp_lift, ← comp_lift]
        exact toUnit_TF_comp_left _
      have hm := g.mult (ε x) (ε y)
      rw [← map_add ε] at hm
      have h0 := genVal_corr (u := u) D.P.isLB hm (y := 𝟙 (Sp ℂ))
        (z := Sum.elim ![A.ct (x + y) + z, A.ct (x + y), z, 0] (cubeLift ![A.ct x, A.ct y, z]))
        (z' := Sum.elim ![A.ct x + z, A.ct x, z, 0] ![A.ct y + z, A.ct y, z, 0])
        (by
          rintro (k | k)
          · exact hl _ k
          · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans (isLift_cube u _ k)))
        (by
          rintro (k | k)
          · exact hl _ k
          · exact hl _ k)
        (fun f => by
          erw [Fintype.prod_sum_type, Fintype.prod_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          erw [show ∏ I : thK, f (cubeLift ![A.ct x, A.ct y, z] I) ^ thε I = _ from
            prod_thK fun I => f (∑ a ∈ I, ![A.ct x, A.ct y, z] a)]
          simp only [sum_three, Finset.sum_singleton, Finset.sum_empty, Matrix.cons_val, Fin.prod_univ_four,
            Out.DegPre.gtε, zpow_neg, zpow_one, map_add]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_inv]
          abel)
      have h1 := genVal_mul_of (rfl : genVal u D.P.isLB (g.s (ε (x + y))) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ))
        ![A.ct (x + y) + z, A.ct (x + y), z, 0] = _) (genVal_pull_of hp
        (genVal_cube_of_face D.P.isLB ah _ D.cub.isGen (D.cub.face 0) _))
      have h2 := genVal_mul_of (rfl : genVal u D.P.isLB (g.s (ε x)) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ))
        ![A.ct x + z, A.ct x, z, 0] = _) (rfl : genVal u D.P.isLB (g.s (ε y))
        (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ![A.ct y + z, A.ct y, z, 0] = _)
      exact (_root_.mul_one _).symm.trans (h1.symm.trans (h0.trans h2)))
  obtain ⟨w, hw⟩ := expChar_surjective t
  refine ⟨(w, z), TorusExt.gt_ext (hb w) fun x => ?_⟩
  obtain ⟨x, rfl⟩ := ε.surjective x
  exact TorusExtChar.corr_of_genVal (u := u) D.P.isLB ((ex0 _).isGen _) (g.isGen _) (is_lift_exponential_zero hct hxb (w, z) x) (hl x)
    (fun _ => rfl) ((hxs _ x).trans (congrArg Units.val (DFunLike.congr_fun hw (Multiplicative.ofAdd x))))
include ah hct hxb hxs in

theorem gtAct {oa : D.OAct O} (hact : ∀ (a : O) z, u.ex (A.F a z) = u.ex z ≫ oa.onB.act a) (r : O) (v : A.V) :
    GtAct oa r (ex0 v) (ex0 (A.actV r v)) := by
  refine ⟨by rw [analyticTorusPoint_base_eq_holUnif_ex hxb, analyticTorusPoint_base_eq_holUnif_ex hxb, AnArc.actV_snd, hact, Category.assoc], fun w hw h₀ x => ?_⟩
  obtain ⟨x, rfl⟩ := ε.surjective x
  have hp : 𝟙 (Sp ℂ) ≫ (lift (Out.DegPre.cF D ℂ (ε x)) (ex0 v).b).left =
      (lift (u.ex (A.ct x)) (u.ex v.2)).left := by
    rw [Category.id_comp, analyticTorusPoint_base_eq_holUnif_ex hxb, Out.DegPre.cF, ← hct, ← comp_lift]
    exact toUnit_TF_comp_left _
  rw [← map_smul ε]
  refine TorusExtChar.corr_of_genVal (u := u) D.P.isLB
    (DVR.mulGen_isGen _ _ _ _ _ _ _ ((ex0 _).isGen _) (DVR.pullGen_isGen _ _ _ _ hw _)) ((ex0 _).isGen _)
    (z := Sum.elim ![A.ct (star r • x) + v.2, A.ct (star r • x), v.2, 0]
      (rosatiLift (A.F (star r)) (A.F r) (A.ct x) v.2)) ?_ (is_lift_exponential_zero hct hxb _ x) (fun f => ?_) ?_
  · rintro (k | k)
    · exact is_lift_exponential_zero hct hxb _ _ k
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans
        (isLift_rosati (hact (star r)) (hact r) _ _ k))
  · erw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_four, Fin.prod_univ_six, rosatiLift, Out.rosatiε,
      Out.DegPre.gtε, Matrix.cons_val, zpow_neg, zpow_one, A.ct_smul, AnArc.actV_snd]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · have h1 := genVal_mul_of (hxs v (star r • x)) (genVal_pull_of hp
      ((genVal_rosati D.P.isLB ah (hact (star r)) (hact r) w hw h₀).2 _ _))
    exact h1.trans ((_root_.mul_one _).trans (hxs (A.actV r v) x).symm)
end Points
theorem corr_of_genVal_frac {B : Over (Sp ℂ)} [GrpObj B] {L : LB B.left} {g : ℕ} {u : HolUnif B L g} (hL : L.IsLB)
    {K K' : Type} [Fintype K] [Fintype K'] {φ : K → ((Out.TK ℂ).left ⟶ B.left)} {ε : K → ℤ}
    {φ' : K' → ((Out.TK ℂ).left ⟶ B.left)} {ε' : K' → ℤ} {t : LB.Gen (LB.LinComb L φ ε)}
    {t' : LB.Gen (LB.LinComb L φ' ε')} (ht : t.IsGen) (ht' : t'.IsGen) {z : K → Fin g → ℂ} {z' : K' → Fin g → ℂ}
    (hz : IsLift u φ (Out.jFK (R := ℂ) ℂ) z) (hz' : IsLift u φ' (Out.jFK (R := ℂ) ℂ) z')
    (hs : ∀ f : (Fin g → ℂ) → ℂˣ, ∏ k, f (z k) ^ ε k = ∏ k, f (z' k) ^ ε' k)
    (h : genVal u hL t (Out.jFK (R := ℂ) ℂ) z = genVal u hL t' (Out.jFK (R := ℂ) ℂ) z') :
    LB.Gen.Corr L φ ε φ' ε' t t' := by
  have hb : Function.Bijective (algebraMap (FractionRing ℂ) ℂ) := ⟨RingHom.injective _, fun x =>
    ⟨algebraMap ℂ _ x, (IsScalarTower.algebraMap_apply ℂ (FractionRing ℂ) ℂ x).symm⟩⟩
  have : IsIso (CommRingCat.ofHom (algebraMap (FractionRing ℂ) ℂ)) :=
    (RingEquiv.ofBijective _ hb).toCommRingCatIso.isIso_hom
  have : IsIso (Out.jFK (R := ℂ) ℂ) := inferInstanceAs (IsIso (Spec.map _))
  have c := TorusExtChar.corr_of_genVal (u := u) hL (DVR.pullGen_isGen _ _ _ _ ht (Out.jFK (R := ℂ) ℂ))
    (DVR.pullGen_isGen _ _ _ _ ht' (Out.jFK (R := ℂ) ℂ)) (z := z) (z' := z')
    (fun k => (Category.id_comp _).trans (hz k)) (fun k => (Category.id_comp _).trans (hz' k)) hs
    ((genVal_pull_of (Category.id_comp _) h).trans (genVal_pull_of (Category.id_comp _) rfl).symm)
  refine corr_of_val hL fun y J hJ => ?_
  have e := val_corr hJ c (inv (Out.jFK (R := ℂ) ℂ))
  rw [val_pull hJ, val_pull hJ, IsIso.inv_hom_id] at e
  exact e
section Values
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O} {D : Out.DegPre ℂ} [Module O D.X] {ε : A.X ≃ₗ[O] D.X}
  {u : HolUnif D.P.A D.P.L A.gB} (lam : u.Λ = A.abelian₂) (ah : u.IsAH A.Hm fun l => A.chi ⟨l, lam.le l.2⟩)
  (rig : u.IsRig D.rig) (hct : ∀ x, u.ex (A.ct x) = D.c (ε x))
  (hψ : ∀ x, genVal u D.P.isLB (D.psi (ε x)) (Out.jFK (R := ℂ) ℂ) (fun _ => A.ct x) = A.psi x)
include hct in

theorem jFK_xK (x : A.X) : Out.jFK (R := ℂ) ℂ ≫ D.xK (ε x) = (u.ex (A.ct x)).left := by
  rw [hct]; exact ArcModel.jFK_comp_point _
theorem jFK_eSec : Out.jFK (R := ℂ) ℂ ≫ (toUnit (Out.TK ℂ)).left ≫ eSec D.P.A = (u.ex 0).left := by
  rw [← Category.assoc, ArcModel.jFK_comp_toUnit, ex_zero, Category.id_comp]
  rfl
variable (A) in

def tauLift (x y : A.X) : ((PUnit ⊕ PUnit) ⊕ PUnit) ⊕ PUnit → Fin A.gB → ℂ :=
  Sum.elim (Sum.elim (Sum.elim (fun _ => A.ct (x + y)) (fun _ => A.ct x)) (fun _ => A.ct y)) (fun _ => 0)
include hct in

theorem isLift_tau (x y : A.X) :
    IsLift u (Sum.elim (Sum.elim (Sum.elim (fun _ : PUnit => D.xK (ε x + ε y)) (fun _ : PUnit => D.xK (ε x)))
      (fun _ : PUnit => D.xK (ε y))) (fun _ : PUnit => (toUnit (Out.TK ℂ)).left ≫ eSec D.P.A))
      (Out.jFK (R := ℂ) ℂ) (tauLift A x y) := by
  rintro (((_ | _) | _) | _)
  · exact (by rw [map_add]; rfl : _ = Out.jFK (R := ℂ) ℂ ≫ D.xK (ε (x + y))).trans (jFK_xK hct _)
  · exact jFK_xK hct _
  · exact jFK_xK hct _
  · exact jFK_eSec
omit [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] in

theorem tau_isGen (D : Out.DegPre ℂ) (a b : D.X) : (D.tau a b).IsGen :=
  DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (D.psi_gen _) (DVR.invGen_isGen _ _ _ _ (D.psi_gen _)))
    (DVR.invGen_isGen _ _ _ _ (D.psi_gen _))) (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ D.rig_gen _))
include rig in

theorem genVal_rigK : genVal u D.P.isLB D.rigK (Out.jFK (R := ℂ) ℂ) (fun _ => 0) = 1 :=
  genVal_pull_of (f := (toUnit (Out.TK ℂ)).left) (y := Out.jFK (R := ℂ) ℂ) jFK_comp_jK_complex
    (genVal_rig D.P.isLB rig)
include rig hψ in

theorem genVal_tau (x y : A.X) :
    genVal u D.P.isLB (D.tau (ε x) (ε y)) (Out.jFK (R := ℂ) ℂ) (tauLift A x y) = eTwoPi (A.T x y) := by
  have h1 := hψ (x + y)
  rw [map_add ε] at h1
  refine (genVal_mul_of (genVal_mul_of (genVal_mul_of h1 (genVal_inv_of (hψ x))) (genVal_inv_of (hψ y)))
    (genVal_inv_of (genVal_rigK rig))).trans ?_
  have n1 := (A.psi x).ne_zero
  have n2 := (A.psi y).ne_zero
  rw [A.psi_add]
  field_simp
include lam ah rig hct hψ in

theorem tauBal (a : O) {f f' : D.P.A ⟶ D.P.A} (hf : ∀ z, u.ex (A.F a z) = u.ex z ≫ f)
    (hf' : ∀ z, u.ex (A.F (star a) z) = u.ex z ≫ f') : D.TauBal f f' (fun y => a • y) (fun y => star a • y) := by
  intro r hr h₀ x y
  obtain ⟨x, rfl⟩ := ε.surjective x
  obtain ⟨y, rfl⟩ := ε.surjective y
  have hp : Out.jFK (R := ℂ) ℂ ≫ D.pt2 (ε x) (ε y) = (lift (u.ex (A.ct x)) (u.ex (A.ct y))).left := by
    rw [← ArcModel.jFK_comp_point]
    simp only [comp_lift, Out.DegPre.pt2, ← hct]
  beta_reduce
  rw [← map_smul ε, ← map_smul ε]
  refine corr_of_genVal_frac (u := u) D.P.isLB
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (tau_isGen D _ _) (DVR.pullGen_isGen _ _ _ _ hr _)) (tau_isGen D _ _)
    (z := Sum.elim (tauLift A (a • x) y) (rosatiLift (A.F a) (A.F (star a)) (A.ct x) (A.ct y)))
    (z' := tauLift A x (star a • y)) ?_ (isLift_tau hct _ _) (fun f => ?_) ?_
  · rintro (k | k)
    · exact isLift_tau hct _ _ k
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans (isLift_rosati hf hf' _ _ k))
  · simp [Fintype.prod_sum_type, tauLift, rosatiLift, Out.rosatiε, Fin.prod_univ_six, A.ct_smul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · refine (genVal_mul_of (genVal_tau rig hψ _ _) (genVal_pull_of hp
      ((genVal_rosati D.P.isLB ah hf hf' r hr h₀).2 _ _))).trans (Eq.trans ?_ (genVal_tau rig hψ _ _).symm)
    rw [A.T_adj, _root_.mul_one]
end Values
section Primitive
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O} {B : Over (Sp ℂ)} [GrpObj B] {L : LB B.left}
  {u : HolUnif B L A.gB} (hL : L.IsLB) (lam : u.Λ = A.abelian₂) (ah : u.IsAH A.Hm fun l => A.chi ⟨l, lam.le l.2⟩)
  {w : O} {f : B ⟶ B} (hf : ∀ z, u.ex (A.F w z) = u.ex z ≫ f)
omit [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
end Primitive
section Dict
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O} {D : Out.DegPre ℂ} [Module O D.X] {ε : A.X ≃ₗ[O] D.X}
  {u : HolUnif D.P.A D.P.L A.gB} (lam : u.Λ = A.abelian₂) (ah : u.IsAH A.Hm fun l => A.chi ⟨l, lam.le l.2⟩)
  (rig : u.IsRig D.rig) (hct : ∀ x, u.ex (A.ct x) = D.c (ε x))
  (hψ : ∀ x, genVal u D.P.isLB (D.psi (ε x)) (Out.jFK (R := ℂ) ℂ) (fun _ => A.ct x) = A.psi x)
include ah rig hct in

theorem exists_torus_extension_point (v : A.V) : ∃ p : Out.GtPtF D ℂ, (show Sp ℂ ⟶ _ from p.b.left) = (u.ex v.2).left ∧
    ∀ x, genVal u D.P.isLB (p.s (ε x)) (show Sp ℂ ⟶ _ from 𝟙 (Sp ℂ)) ![A.ct x + v.2, A.ct x, v.2, 0] =
      eTwoPi (v.1 x) := by
  obtain ⟨p, hp, hv⟩ := ((TorusExtChar.points_eq_characters D _ u _ _ (A.ct.comp ε.symm.toAddEquiv.toAddMonoidHom) ah
    rig (fun x => by simpa using hct (ε.symm x)) v.2).1 (v.1.comp ε.symm.toAddEquiv.toAddMonoidHom)).exists
  exact ⟨p, hp, fun x => by simpa using hv (ε x)⟩
def dictOf (oa : D.OAct O) (hact : ∀ (a : O) z, u.ex (A.F a z) = u.ex z ≫ oa.onB.act a) : GtDict D oa where
  A := A
  eX := ε
  u := u
  lam_eq := lam
  isAH := ah
  isRig := rig
  ex_act := hact
  ex_ct := hct
  psi_val x j hj := by
    have hz : IsLift u (fun _ : PUnit => D.xK (ε x)) (Out.jFK (R := ℂ) ℂ) fun _ => A.ct x := fun _ => jFK_xK hct x
    refine (valAt'_gen D.P.isLB (D.psi_gen _) hz ((hz.le_iff j).2 fun _ => hj)).trans ?_
    rw [hψ, FrameValue.frameProd, Fintype.prod_unique, zpow_neg, zpow_one]
  ex₀ v := (exists_torus_extension_point lam ah rig hct v).choose
  ex₀_b := analyticTorusPoint_base_eq_holUnif_ex fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.1
  chi_val v x j hj :=
    (valAt'_gen D.P.isLB (Out.GtPtF.isGen _ _) (is_lift_exponential_zero hct (fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.1) v x)
      hj).trans (congrArg (· * _) ((exists_torus_extension_point lam ah rig hct v).choose_spec.2 x))
  add := isAdd lam ah hct (fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.1)
    fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.2
  onto := analyticTorusPoint_surjective lam ah hct (fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.1)
    fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.2
  lin := gtAct lam ah hct (fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.1)
    (fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.2) hact
  ker := isZero_iff lam ah hct (fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.1)
    fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.2
  iota := isIota lam ah rig hct hψ (fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.1)
    fun v => (exists_torus_extension_point lam ah rig hct v).choose_spec.2
end Dict
section Data
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O) (P : Out.PolAV (Sp ℂ))
  (rig : LB.Gen (P.L.pull (eSec P.A))) (rig_gen : rig.IsGen) (cub : CubicalStr P.A ⟨P.L, rig, P.isLB, rig_gen⟩)
  (sym : LB.Gen (LB.LinComb P.L (K := Fin 2) ![(ι[P.A]).left, 𝟙 P.A.left] ![1, -1])) (sym_gen : sym.IsGen)
  (sym_rig : LB.Gen.Corr P.L _ _ _ _ (LB.pullGen P.L _ _ sym (eSec P.A)) (LB.oneGen P.L))
  (u : HolUnif P.A P.L A.gB)
omit [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] in

theorem exists_psiGen (y : A.X) :
    ∃ t : LB.Gen (LB.LinComb P.L (K := PUnit) (Y := Sp ℂ) (fun _ => (u.ex (A.ct y)).left) fun _ => -1),
      t.IsGen ∧ genVal u P.isLB t (𝟙 _) (fun _ => A.ct y) = A.psi y :=
  TorusExtChar.exists_genVal P.isLB _ (fun _ => Category.id_comp _) (A.psi y).ne_zero
def degPre : Out.DegPre ℂ where
  P := P
  rig := rig
  rig_gen := rig_gen
  cub := cub
  sym := sym
  sym_gen := sym_gen
  sym_rig := sym_rig
  X := A.X
  c y := u.ex (A.ct y)
  c_add a b := by rw [map_add, u.ex_add]; rfl
  psi y := LB.pullGen P.L _ _ (exists_psiGen A P u y).choose (Out.jK ℂ)
  psi_gen y := DVR.pullGen_isGen _ _ _ _ (exists_psiGen A P u y).choose_spec.1 _
instance : Module O (degPre A P rig rig_gen cub sym sym_gen sym_rig u).X := A.mod
theorem degPre_psi (y : A.X) : genVal u P.isLB ((degPre A P rig rig_gen cub sym sym_gen sym_rig u).psi y)
    (Out.jFK (R := ℂ) ℂ) (fun _ => A.ct y) = A.psi y :=
  genVal_pull_of jFK_comp_jK_complex (exists_psiGen A P u y).choose_spec.2
variable (lam : u.Λ = A.abelian₂) (ah : u.IsAH A.Hm fun l => A.chi ⟨l, lam.le l.2⟩) (hrig : u.IsRig rig) (oa : P.OAct O)
  (hact : ∀ (a : O) z, u.ex (A.F a z) = u.ex z ≫ oa.act a)
def oAct : (degPre A P rig rig_gen cub sym sym_gen sym_rig u).OAct O where
  onB := oa
  c_lin a y := (congrArg u.ex (A.ct_smul a y)).trans (hact a _)
  tau_bal a := tauBal (D := degPre A P rig rig_gen cub sym sym_gen sym_rig u) (ε := LinearEquiv.refl O A.X) lam ah hrig
    (fun _ => rfl) (degPre_psi A P rig rig_gen cub sym sym_gen sym_rig u) a (hact a) (hact (star a))
def dict : GtDict (degPre A P rig rig_gen cub sym sym_gen sym_rig u)
    (oAct A P rig rig_gen cub sym sym_gen sym_rig u lam ah hrig oa hact) :=
  dictOf (D := degPre A P rig rig_gen cub sym sym_gen sym_rig u) (ε := LinearEquiv.refl O A.X) lam ah hrig
    (fun _ => rfl) (degPre_psi A P rig rig_gen cub sym sym_gen sym_rig u) _ hact
end Data
end GlobalTheory.ArcOfModel


