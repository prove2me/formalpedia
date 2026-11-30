-- Prove2me | Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:17:28.889658+00:00
-- url     : https://prove2.me/theorems/908766c3-7dc4-5e65-bd8d-e368e90620c9
-- title:
--   Nonempty Val Ext Of Over La
-- statement:
--   Definitions and structural lemmas for Nonempty Val Ext Of Over La, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyValExtOfOverLa.lean

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawLogarithm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyClosedValuedExtensionOfCDVR
import Definitions.hex_45.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartLocalDepthLeOfValuedExtensionBound
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_5d.hex_8f.Thm_GlobalTheory_CharDepth_exists_addValuation_mul_log
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ed.hex_8e.Thm_GlobalTheory_FormalLog_cc_om
import Theorems.hex_3a.hex_3b.Thm_GlobalTheory_FormalLog_constantCoeff_prim
import Theorems.hex_cf.hex_2f.Thm_GlobalTheory_FormalLog_logOf_add
import Theorems.hex_0c.hex_c6.Thm_GlobalTheory_FormalLog_pderiv_logOf
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_53.hex_4d.Thm_GlobalTheory_LawLog_cc_oneVar
import Theorems.hex_b9.hex_17.Thm_GlobalTheory_LawLog_cc_twoVars
import Theorems.hex_05.hex_96.Thm_GlobalTheory_LawLog_coeff_single_oneVar
import Theorems.hex_52.hex_b0.Thm_GlobalTheory_LawLog_hs_oneVar
import Theorems.hex_f3.hex_7a.Thm_GlobalTheory_LawLog_hs_twoVars
import Theorems.hex_47.hex_fb.Thm_GlobalTheory_LawLog_subst_oneVar
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FactorDepth
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.LawLog
section Log
open MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {d : ℕ}
def logFGLOf (v : AddValuation C (WithTop ℝ)) (G : FGLaw C d)
    (hG : ∀ a, MvIsInt v (subst (twoVars C d) (G.F a))) : LogFGL v d where
  lg a := subst (oneVar C d) (GlobalTheory.FormalLog.logOf G a)
  lg_const a := constantCoeff_subst_eq_zero hs_oneVar cc_oneVar (GlobalTheory.FormalLog.constantCoeff_prim _)
  lg_lin a b := by
    rw [coeff_single_oneVar]
    have h := congrArg constantCoeff (GlobalTheory.FormalLog.pderiv_logOf G a b)
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add] at h
    have h2 := congrFun (congrFun (GlobalTheory.FormalLog.cc_om G) a) b
    simp only [Matrix.map_apply, Matrix.one_apply] at h2
    simpa [h2] using h
  F a := subst (twoVars C d) (G.F a)
  F_int := hG
  F_const a := constantCoeff_subst_eq_zero hs_twoVars cc_twoVars (G.const a)
  lg_F a := by
    have hp : ∀ (j : Fin 2) i, constantCoeff (pt C (n := 2) d j i) = 0 := fun j i => by simp [pt]
    have e0 : (fun b => (X (Sum.inl b) : MvPowerSeries (Fin d ⊕ Fin d) C)) =
        fun i => subst (twoVars C d) (pt C (n := 2) d 0 i) := by
      funext i; rw [pt, subst_X hs_twoVars]; simp [twoVars]
    have e1 : (fun b => (X (Sum.inr b) : MvPowerSeries (Fin d ⊕ Fin d) C)) =
        fun i => subst (twoVars C d) (pt C (n := 2) d 1 i) := by
      funext i; rw [pt, subst_X hs_twoVars]; simp [twoVars]
    rw [e0, e1, subst_oneVar _ cc_twoVars _ G.const, subst_oneVar _ cc_twoVars _ (hp 0),
      subst_oneVar _ cc_twoVars _ (hp 1), ← subst_add hs_twoVars]
    congr 1
    exact GlobalTheory.FormalLog.logOf_add G a
end Log
section Val
variable {T : CDVR} {p : ℕ} [Fact p.Prime] (X : ValExt T p)
theorem log_v_p_neg : Real.log (X.v (p : X.C) : ℝ) < 0 := by
  have hp0 : (p : X.C) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpos : (0 : ℝ) < (X.v (p : X.C) : ℝ) := by
    have : X.v (p : X.C) ≠ 0 := by simpa using (Fact.out : p.Prime).ne_zero
    exact_mod_cast pos_iff_ne_zero.2 this
  have hle : X.v (p : X.C) ≤ 1 := by
    have := X.ints.map_le_one (p : X.O)
    rwa [map_natCast] at this
  have hne : X.v (p : X.C) ≠ 1 := fun h =>
    X.nonunit.out (X.ints.isUnit_of_one' (by rwa [map_natCast]))
  exact Real.log_neg hpos (by exact_mod_cast lt_of_le_of_ne hle hne)
def vX_vp : AddValuation X.C (WithTop ℝ) :=
  (exists_addValuation_mul_log X.v (Real.log (X.v (p : X.C) : ℝ))⁻¹ (inv_lt_zero.2 (log_v_p_neg X))).choose
theorem vX_vp_apply {x : X.C} (hx : x ≠ 0) :
    vX_vp X x = (((Real.log (X.v (p : X.C) : ℝ))⁻¹ * Real.log (X.v x : ℝ) : ℝ) : WithTop ℝ) :=
  (exists_addValuation_mul_log X.v _ (inv_lt_zero.2 (log_v_p_neg X))).choose_spec x hx
theorem isIntV_iff (x : X.C) : IsIntV (vX_vp X) x ↔ X.v x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp [IsIntV]
  have hpos : (0 : ℝ) < (X.v x : ℝ) := by
    have : X.v x ≠ 0 := by simpa using hx
    exact_mod_cast pos_iff_ne_zero.2 this
  have hl := inv_lt_zero.2 (log_v_p_neg X)
  have h1 : Real.log (X.v x : ℝ) ≤ 0 ↔ X.v x ≤ 1 := by
    rw [Real.log_nonpos_iff hpos.le]; exact_mod_cast Iff.rfl
  rw [IsIntV, vX_vp_apply X hx, ← WithTop.coe_zero, WithTop.coe_le_coe, ← h1]
  exact ⟨fun h => by by_contra hn; nlinarith [mul_pos_of_neg_of_neg hl (neg_neg_of_pos (not_le.1 hn))],
    fun h => mul_nonneg_of_nonpos_of_nonpos hl.le h⟩
def jX : T.V →+* X.C := X.ιF.comp (algebraMap T.V T.Fr)
theorem isIntV_jX (r : T.V) : IsIntV (vX_vp X) (jX X r) := by
  rw [isIntV_iff, jX, RingHom.comp_apply, X.comp]
  exact X.ints.map_le_one _
end Val
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
section Exponents
abbrev rk (f : Lt1 Dw) : ℕ := f.2.val + 1
theorem rk_le (f : Lt1 Dw) : rk f ≤ Dw.mult f.1 := f.2.isLt
def gap (Dw : Datum H) (a : (E →+* ℂ) × ℕ → ℕ) (f : Lt1 Dw) : ℕ :=
  a (f.1, f.2.val) - if rk f < Dw.mult f.1 then a (f.1, rk f) else 0
def degP (cx : Lt1 Dw → ℕ) : ℕ := ∑ f, rk f * cx f
def prodP (C : Type) [Field C] (cx : Lt1 Dw → ℕ) :
    MvPolynomial (Σ b : (Σ f : Lt1 Dw, Fin (rk f)), Fin (rk b.1)) C :=
  ∏ f : Lt1 Dw, MvPolynomial.rename (fun ℓ : (Σ _ : Fin (rk f), Fin (rk f)) =>
    (⟨⟨f, ℓ.1⟩, ℓ.2⟩ : Σ b : (Σ f : Lt1 Dw, Fin (rk f)), Fin (rk b.1))) (detPow C (rk f) (cx f))
end Exponents
variable {Xo : Moduli Dw l} {c : Coeff l}
section Chart
variable [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} (Ch : IntegralChartA3 Xo c T io y)
  {p : ℕ} [Fact p.Prime] (X : ValExt T p)
def lawX : FGLaw X.C (chD Ch.ch) := letI := io.toAlgebra; GlobalTheory.FBMap.mapLaw X.ιF Ch.ch.B.G
theorem lawX_F (a : Fin (chD Ch.ch)) : (lawX Ch X).F a = MvPowerSeries.map (jX X) (Ch.FT a) := by
  let _ := io.toAlgebra
  show MvPowerSeries.map X.ιF (Ch.ch.B.G.F a) = _
  rw [Ch.gen.1.1 a, jX, MvPowerSeries.map_comp]; rfl
def fgl : LogFGL (vX_vp X) (chD Ch.ch) :=
  logFGLOf (vX_vp X) (lawX Ch X) fun a α => by
    have e : MvPowerSeries.subst (twoVars X.C _) ((lawX Ch X).F a) =
        MvPowerSeries.map (jX X) (MvPowerSeries.subst (twoVars T.V _) (Ch.FT a)) := by
      rw [lawX_F, MvPowerSeries.map_subst hs_twoVars]
      congr 1
      funext q
      simp [twoVars]
    rw [e, MvPowerSeries.coeff_map]
    exact isIntV_jX X _
def actX (a : 𝓞 E) : Fin (chD Ch.ch) → MvPowerSeries (Fin (chD Ch.ch)) X.C :=
  fun i => MvPowerSeries.subst (oneVar X.C _) (MvPowerSeries.map (jX X) (Ch.actT a i))
def lieVec (ℓ : Lt1 Dw) : Fin (chD Ch.ch) → X.C := fun e => jX X (Ch.uvecT ℓ e)
def frame (f : Lt1 Dw) : Fin (rk f) → Fin (chD Ch.ch) → X.C :=
  fun a => lieVec Ch X ⟨f.1, Fin.castLE (rk_le f) a⟩
def nuFacC (f : Lt1 Dw) (k : ℕ) : EReal := detDepth (fgl Ch X) (frame Ch X f) k
def nuProdC (cx : Lt1 Dw → ℕ) : EReal :=
  depth (fun _ : (Σ f : Lt1 Dw, Fin (rk f)) => fgl Ch X) (fun b => frame Ch X b.1) (prodP X.C cx)
def nuLocOf (e k : ℕ) {n : ℕ} (P : MvPolynomial (LtN Dw n) T.Fr) : EReal :=
  letI := io.toAlgebra
  ⨅ (f : PS T.Fr n Ch.ch.d) (_ : IsIntPS T f),
    letI := io.toAlgebra
    nval T.V e (nabValN Ch.ch.B T.Fr Ch.ch.h H.w0 k f (fun ℓ => ℓ.2.2) (fun ℓ => Ch.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) P)
end Chart
section Point
variable [StarRing (𝓞 E)] (p : ℕ) [Fact p.Prime] {T : CDVR} {io : c.F →+* T.Fr} (y : IntFr Xo c T io)
def nuFac (f : Lt1 Dw) (k : ℕ) : EReal :=
  ⨅ (Ch : IntegralChartA3 Xo c T io y) (X : ValExt T p), nuFacC Ch X f k
def nuP (cx : Lt1 Dw → ℕ) : EReal := ∑ f, nuFac p y f (cx f)
def nuProd (cx : Lt1 Dw → ℕ) : EReal :=
  ⨅ (Ch : IntegralChartA3 Xo c T io y) (X : ValExt T p), nuProdC Ch X cx
variable {p y}
end Point
section Columns
def polyP {k : Type} [Field k] {n : ℕ} (B : ∀ f : Lt1 Dw, Fin (rk f) → Fin n → k) (cx : Lt1 Dw → ℕ) :
    MvPolynomial (LtN Dw n) k :=
  ∏ f : Lt1 Dw, (GlobalTheory.CombMinor.cMat (r := Dw.mult) f.1 (rk f) (rk_le f) (B f)).det ^ cx f
def IsIsoCols (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (p : ℕ) (τ : E →+* ℂ) {i n : ℕ} (S : Set (Fin n))
    (B : Fin i → Fin n → T.V) : Prop :=
  (∀ b j, j ∉ S → B b j = 0) ∧
  (∃ r : Fin i → Fin n, IsUnit (Matrix.of fun b b' => B b (r b')).det) ∧
  ∀ N : ℕ, ∃ x : Fin i → Fin n → 𝓞 E, (∀ b j, j ∉ S → x b j = 0) ∧
    (∀ b j, ∃ z : T.V, io (embK c τ (x b j)) = algebraMap T.V T.Fr (B b j + (p : T.V) ^ N * z)) ∧
    ∀ b b', ∑ j, x b j * H.bar (x b' j) ∈ Ideal.span {(p : 𝓞 E) ^ N}
def IsCols (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (p : ℕ) (cx : Lt1 Dw → ℕ) {n : ℕ}
    (B : ∀ f : Lt1 Dw, Fin (rk f) → Fin n → T.V) : Prop :=
  ∃ blk : (Σ f : {f : Lt1 Dw // cx f ≠ 0}, Fin (2 * rk f.1)) ↪ Fin n,
    ∀ f : {f : Lt1 Dw // cx f ≠ 0}, IsIsoCols c T io p f.1.1 (Set.range fun j => blk ⟨f, j⟩) (B f.1)
def polyT {T : CDVR} {n : ℕ} (B : ∀ f : Lt1 Dw, Fin (rk f) → Fin n → T.V) (cx : Lt1 Dw → ℕ) :
    MvPolynomial (LtN Dw n) T.Fr :=
  polyP (fun f b j => algebraMap T.V T.Fr (B f b j)) cx
end Columns
section Generic
def dimFlag (Dw : Datum H) : ℕ := Dw.dim + ∑ τ : E →+* ℂ, (Dw.mult τ).choose 2
variable {O : Type} [CommRing O] {β : O →+* c.F} {T : CDVR} {io : c.F →+* T.Fr}
def ptF (y : IntFr Xo c T io) : Sp T.Fr ⟶ Xo.XF c :=
  letI := io.toAlgebra; CompSplitPfB.cspB_lift y.1.x y.1.x_over
def OnComp (Z : Comp Xo c) (y : IntFr Xo c T io) : Prop := ∀ q, ptF y q ∈ (Z : Set (Xo.XF c))
def IsExtension (Y : Model Xo c β) (y : IntFr Xo c T io) (yt : Sp T.V ⟶ Y.X)
    (ut : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Sp (DualNumber T.V) ⟶ Y.t.G.left)) : Prop :=
  letI := io.toAlgebra
  spMap (algebraMap T.V T.Fr) ≫ yt = ptF y ≫ Y.j ∧ (∀ τ i, IsTanAtG Y.t yt (ut τ i)) ∧
    ∀ τ i, ∃ u' : Sp (DualNumber T.Fr) ⟶ Y.oF.t.G.left,
      u' ≫ Y.oF.t.G.hom = spMap (algebraMap T.Fr (DualNumber T.Fr)) ≫ ptF y ∧
      u' ≫ Y.m0.toSABMap.φ = y.1.u τ i ∧
      u' ≫ Y.m.φ = spMap (dualMap (algebraMap T.V T.Fr)) ≫ ut τ i
def FlagsDefinedOver {X0 : Scheme.{0}} (t : SAB H X0) {k : Type} [Field k] (x : Sp k ⟶ X0)
    (u : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Sp (DualNumber k) ⟶ t.G.left)) {k' : Type} [Field k'] (φ : k' →+* k) :
    Prop :=
  ∃ (x' : Sp k' ⟶ X0) (v : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Sp (DualNumber k') ⟶ t.G.left)),
    spMap φ ≫ x' = x ∧ (∀ τ j, IsTanAtG t x' (v τ j)) ∧
    ∀ τ i, ∃ cf : Fin (Dw.mult τ) → k, (∀ j, i < j → cf j = 0) ∧
      IsCombAtG t x (fun j => spMap (dualMap φ) ≫ v τ j) cf (u τ i)
def TrdegGe (k : Type) [Field k] (n : ℕ) : Prop :=
  ∃ t : Fin n → k, AlgebraicIndependent (⊥ : Subfield k) t
def IsGen (Y : Model Xo c β) (y : IntFr Xo c T io) : Prop :=
  ∃ (yt : Sp T.V ⟶ Y.X) (ut : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Sp (DualNumber T.V) ⟶ Y.t.G.left)),
    IsExtension Y y yt ut ∧
    ∀ (k' : Type) [Field k'] (φ : k' →+* ResidueField T.V),
      FlagsDefinedOver (Dw := Dw) Y.t (spMap (residue T.V) ≫ yt)
        (fun τ i => spMap (dualMap (residue T.V)) ≫ ut τ i) φ →
      TrdegGe k' (dimFlag Dw)
def GenEx (Y : Model Xo c β) (Z : Comp Xo c) (la : HeightOneSpectrum (𝓞 c.F)) : Prop :=
  ∃ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (_ : OverLa la T.V io e) (y : IntFr Xo c T io), OnComp Z y ∧ IsGen Y y
end Generic
section Osc
variable [StarRing (𝓞 E)] {p : ℕ} [Fact p.Prime]
def nuPSup (cls : ∀ (T : CDVR) (io : c.F →+* T.Fr), IntFr Xo c T io → Prop) (la : PointsOfFlagModel.abelian₂ p c)
    (cx : Lt1 Dw → ℕ) : EReal :=
  ⨆ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (_ : OverLa la.1 T.V io e) (y : IntFr Xo c T io) (_ : cls T io y),
    nuP p y cx
def nuPInf (cls : ∀ (T : CDVR) (io : c.F →+* T.Fr), IntFr Xo c T io → Prop) (la : PointsOfFlagModel.abelian₂ p c)
    (cx : Lt1 Dw → ℕ) : EReal :=
  ⨅ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (_ : OverLa la.1 T.V io e) (y : IntFr Xo c T io) (_ : cls T io y),
    nuP p y cx
def eLoc {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β) (Z : Comp Xo c) (la : PointsOfFlagModel.abelian₂ p c)
    (cx : Lt1 Dw → ℕ) : EReal :=
  nuPSup (fun _ _ y => OnComp Z y ∧ y.IsAlg) la cx - nuPInf (fun _ _ y => OnComp Z y ∧ IsGen Y y) la cx
def ePLoc {O : PointsOfFlagModel.abelian₂ p c → Type} [∀ la, CommRing (O la)] {β : ∀ la, O la →+* c.F}
    (Y : ∀ la, Model Xo c (β la)) (cx : Lt1 Dw → ℕ) : EReal :=
  ⨆ (la : PointsOfFlagModel.abelian₂ p c) (Z : Comp Xo c), eLoc (Y la) Z la cx
variable {cls : ∀ (T : CDVR) (io : c.F →+* T.Fr), IntFr Xo c T io → Prop} {la : PointsOfFlagModel.abelian₂ p c} {cx : Lt1 Dw → ℕ}
end Osc
example : ∑ j ∈ Finset.range 3, (if 0 < j + 1 then (fun i => if i = 0 then 5 else 2) j -
    (if j + 1 < 3 then (fun i => if i = 0 then 5 else 2) (j + 1) else 0) else 0) = 5 := by decide
example (n : ℕ) (f : Lt1 Dw) : gap Dw (fun _ => n) f = if rk f < Dw.mult f.1 then 0 else n := by
  unfold gap; split_ifs <;> simp
example {k : Type} [Field k] {n : ℕ} (B : ∀ f : Lt1 Dw, Fin (rk f) → Fin n → k) : polyP B 0 = 1 := by
  simp [polyP]
example (k : Type) [Field k] : TrdegGe (RatFunc k) 1 :=
  ⟨fun _ => RatFunc.X, algebraicIndependent_unique_type_iff.2 fun h => by
    let e := (algebraMap k (RatFunc k)).rangeRestrictFieldEquiv
    let g : (⊥ : Subfield (RatFunc k)) →+* k := e.symm.toRingHom.comp (Subfield.inclusion bot_le)
    refine RatFunc.transcendental_X (K := k) (h.ringHom_of_comp_eq g (RingHom.id _) g.injective ?_)
    ext z
    exact congrArg Subtype.val (e.apply_symm_apply (Subfield.inclusion bot_le z))⟩
end GlobalTheory.FactorDepth


