-- Prove2me | solution 2 for UpperTheory.V.Z.Kato.Sym.pIsog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:51:10.338152+00:00
-- url     : https://prove2.me/submissions/1b8fbf28-01d9-41c1-892a-1336829557a2

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_03.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvEx
import Definitions.hex_6d.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvComp
import Definitions.hex_2b.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_PtOfDif
import Definitions.hex_3a.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_KumCongr
import Definitions.hex_de.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_EOmZero
import Definitions.hex_52.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SiegelAdmissibleToRat
import Definitions.hex_aa.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpecAlt
import Definitions.hex_da.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SgIsog
import Definitions.hex_95.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_Square
import Definitions.hex_c1.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CastEqZeroOf
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Sieg_Gal_Cj_congr
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_Sieg_Gal_Rel_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_60.hex_63.Thm_UpperTheory_V_Z_Kato_Sym_cmp
import Theorems.hex_1d.hex_14.Thm_UpperTheory_V_Z_Kato_Sym_galDg
import Theorems.hex_53.hex_fd.Thm_UpperTheory_V_Z_Kato_Sym_lgB
import Theorems.hex_28.hex_35.Thm_UpperTheory_V_Z_Kato_Sym_mvComp
import Theorems.hex_99.hex_d1.Thm_UpperTheory_V_Z_Kato_Sym_mvEx
import Theorems.hex_43.hex_73.Thm_UpperTheory_V_Z_Kato_Sym_rowB
import Theorems.hex_57.hex_b9.Thm_UpperTheory_V_Z_Kato_Sym_sgB
import Theorems.hex_bb.hex_b4.Thm_UpperTheory_V_Z_Kato_Sym_sgIsog
import Theorems.hex_a9.hex_15.Thm_UpperTheory_V_Z_Kato_Sym_sumB
import Theorems.hex_dd.hex_38.Thm_UpperTheory_V_Z_Kato_Sym_sumMv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4
namespace UpperTheory.V.Z.Kato.Sym
private theorem mul_eq_up (k M : ℕ) [NeZero k] [NeZero M] (x : Row M) (i : Fin 2) (z : ZMod (k * M))
    (h : ZMod.castHom (dvd_mul_left M k) (ZMod M) z = x i) : up k M x i = (k : ZMod (k * M)) * z := by
  haveI : NeZero (k * M) := ⟨mul_ne_zero (NeZero.ne k) (NeZero.ne M)⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
  rw [map_natCast] at h
  simp only [up]
  rw [← h, ZMod.val_natCast, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq n M).mul_left' k
private theorem cast_eq_zero_of (k M : ℕ) [NeZero k] [NeZero M] (z : ZMod (k * M))
    (h : (k : ZMod (k * M)) * z = 0) : ZMod.castHom (dvd_mul_left M k) (ZMod M) z = 0 := by
  haveI : NeZero (k * M) := ⟨mul_ne_zero (NeZero.ne k) (NeZero.ne M)⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero (NeZero.ne k)) h
private theorem lift_ex (k M : ℕ) (w : ZMod M) : ∃ z : ZMod (k * M), ZMod.castHom (dvd_mul_left M k) (ZMod M) z = w :=
  ZMod.castHom_surjective _ w
private theorem inF_ex (k M : ℕ) (x : Row M) : ∃ x', InF k M x x' := by
  obtain ⟨z, hz⟩ := lift_ex k M (x 1)
  exact ⟨![up k M x 0, z], rfl, hz⟩
private theorem inF_two (k M : ℕ) [NeZero k] [NeZero M] (x : Row M) (x' : Row (k * M)) (h : InF k M x x')
    (hx : (2 : ZMod M) • x ≠ 0) : (2 : ZMod (k * M)) • x' ≠ 0 := by
  intro h0
  apply hx
  obtain ⟨z, hz⟩ := lift_ex k M (x 0)
  have a0 : (2 : ZMod (k * M)) * x' 0 = 0 := congrFun h0 0
  have a1 : (2 : ZMod (k * M)) * x' 1 = 0 := congrFun h0 1
  have b0 : (2 : ZMod M) * x 0 = 0 := by
    rw [h.1, mul_eq_up k M x 0 z hz, mul_left_comm] at a0
    have := cast_eq_zero_of k M _ a0
    rwa [map_mul, hz, map_ofNat] at this
  have b1 : (2 : ZMod M) * x 1 = 0 := by
    have := congrArg (ZMod.castHom (dvd_mul_left M k) (ZMod M)) a1
    rw [map_mul, map_ofNat, map_zero] at this
    rw [← h.2]; exact this
  funext i
  fin_cases i
  · exact b0
  · exact b1
private theorem rt_zero {M : ℕ} (x : Row M) (γ : SL(2, ℤ)) : rt x γ 0 = x 0 * (γ.1 0 0 : ℤ) + x 1 * (γ.1 1 0 : ℤ) := by
  simp [rt, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
private theorem rt_one' {M : ℕ} (x : Row M) (γ : SL(2, ℤ)) : rt x γ 1 = x 0 * (γ.1 0 1 : ℤ) + x 1 * (γ.1 1 1 : ℤ) := by
  simp [rt, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
private theorem rt_rt {M : ℕ} (x : Row M) (γ δ : SL(2, ℤ)) : rt (rt x γ) δ = rt x (γ * δ) := by
  simp only [rt, Matrix.vecMul_vecMul, Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul]
private theorem rt_id {M : ℕ} (x : Row M) : rt x 1 = x := by
  simp [rt]
private theorem inF_rt (k M : ℕ) [NeZero k] [NeZero M] (γ γ' : SL(2, ℤ))
    (hg : !![(k : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * !![(k : ℤ), 0; 0, 1])
    (x : Row M) (x' : Row (k * M)) (h : InF k M x x') : InF k M (rt x γ') (rt x' γ) := by
  have hk : (k : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have e00 : γ'.1 0 0 = γ.1 0 0 := by
    have := congrFun (congrFun hg 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    exact mul_left_cancel₀ hk (by linarith)
  have e01 : γ'.1 0 1 = k * γ.1 0 1 := by
    have := congrFun (congrFun hg 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  have e10 : γ.1 1 0 = k * γ'.1 1 0 := by
    have := congrFun (congrFun hg 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  have e11 : γ'.1 1 1 = γ.1 1 1 := by
    have := congrFun (congrFun hg 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  obtain ⟨z, hz⟩ := lift_ex k M (x 0)
  have h0 : x' 0 = k * z := h.1.trans (mul_eq_up k M x 0 z hz)
  have h1 : ZMod.castHom (dvd_mul_left M k) (ZMod M) (x' 1) = x 1 := h.2
  constructor
  · rw [mul_eq_up k M (rt x γ') 0 (z * (γ'.1 0 0 : ℤ) + x' 1 * (γ'.1 1 0 : ℤ))
      (by rw [rt_zero, map_add, map_mul, map_mul, hz, h1, map_intCast, map_intCast]), rt_zero, h0, e00, e10]
    push_cast; ring
  · show ZMod.castHom (dvd_mul_left M k) (ZMod M) (rt x' γ 1) = _
    rw [rt_one', rt_one', h0, map_add, map_mul, map_mul, map_mul, hz, h1, map_intCast, map_intCast, map_natCast, e01, e11]
    push_cast; ring
private theorem rel_inv (k : ℕ) (γ γ' : SL(2, ℤ))
    (hg : !![(k : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * !![(k : ℤ), 0; 0, 1]) :
    !![(k : ℤ), 0; 0, 1] * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      ((γ'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * !![(k : ℤ), 0; 0, 1] := by
  have a : ((γ'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * γ' = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have b : (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc _ = (((γ'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * γ') * !![(k : ℤ), 0; 0, 1] * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [a, one_mul]
    _ = _ := by rw [mul_assoc _ (γ' : Matrix (Fin 2) (Fin 2) ℤ), ← hg, mul_assoc, mul_assoc, b, mul_one]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}
private theorem inF_gr (k M : ℕ) [NeZero k] [NeZero M] (s : Ω ≃ₐ[ℚ] Ω)
    (x : Row M) (x' : Row (k * M)) (h : InF k M x x') : InF k M (gr M s x) (gr (k * M) s x') := by
  have H := (rowB Ω M (Nat.pos_of_ne_zero (NeZero.ne M))).2.2.2 k (Nat.pos_of_ne_zero (NeZero.ne k))
  refine ⟨h.1, ?_⟩
  rw [H.2.2.2.2.1 s x']
  show cyc M s * dn k M x' 1 = cyc M s * x 1
  rw [h.2]
private theorem mv_cancel (X : Tower Ω ε) (m : ℕ) (hm : 0 < m) (τ τ' : X.K ≃+* X.K) (s s' : Ω ≃ₐ[ℚ] Ω) (hτ : admitted X τ s)
    (hτ' : admitted X τ' s') (u v : X.K) (P Q R : Pt X m) (hP : IsPt X m u v P) (hQ : IsPt X m (τ u) (τ v) Q)
    (hR : IsPt X m (τ' (τ u)) (τ' (τ v)) R) (f : X.Kˣ) (h1 : Mv X m τ s P Q 1) (h2 : Mv X m (τ.trans τ') (s' * s) P R f) :
    Mv X m τ' s' Q R f := by
  have E := mvEx Ω ε X m hm τ' s' hτ' _ _ Q hQ
  obtain ⟨f0, -, h0⟩ := E.1 R hR
  have hc := mvComp Ω ε X m hm τ τ' s s' hτ hτ' u v P Q R hP hQ hR 1 f0 h1 h0
  rw [map_one, one_pow, one_mul] at hc
  have hA := (admB Ω ε X).2.2.2.1 τ s τ' s' hτ hτ'
  exact (E.2.2.2 R hR f0 f h0).2 (((mvEx Ω ε X m hm _ _ hA u v P hP).2.2.2 R hR f0 f hc).1 h2)
private theorem mv_swap (X : Tower Ω ε) (m : ℕ) (hm : 0 < m) (τ ρ ρ' : X.K ≃+* X.K) (s : Ω ≃ₐ[ℚ] Ω) (hτ : admitted X τ 1)
    (hρ : admitted X ρ s) (hρ' : admitted X ρ' s) (hc : ∀ f, ρ' (τ f) = τ (ρ f)) (u v u' v' : X.K) (hu : ρ u = u') (hv : ρ v = v')
    (P P' Q Q' : Pt X m) (hP : IsPt X m u v P) (hP' : IsPt X m u' v' P') (hQ : IsPt X m (τ u) (τ v) Q)
    (hQ' : IsPt X m (τ u') (τ v') Q') (h1 : Mv X m τ 1 P Q 1) (h2 : Mv X m τ 1 P' Q' 1) (f : X.Kˣ)
    (h3 : Mv X m ρ s P P' f) : Mv X m ρ' s Q Q' (unU X τ f) := by
  subst hu hv
  have h4 := mvComp Ω ε X m hm ρ τ s 1 hρ hτ u v P P' Q' hP hP' hQ' f 1 h3 h2
  have hA := (admB Ω ε X).2.2.2.1 ρ s τ 1 hρ hτ
  have h5 : Mv X m (ρ.trans τ) (1 * s) P Q' (unU X τ f) := by
    refine ((mvEx Ω ε X m hm _ _ hA u v P hP).2.2.2 Q' hQ' _ _ h4).2 ?_
    rw [((lgB Ω ε X m hm).2.2.2.2.2.2 1 1).2.1, mul_one]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h | h
    · subst h
      exact ⟨_, by rw [pow_one]; exact (mul_inv_cancel_left _ _).symm⟩
    · haveI : Fact (1 < m) := ⟨h⟩
      exact ⟨1, by rw [ZMod.val_one, pow_one, one_pow, mul_one]⟩
  have e : ρ.trans τ = τ.trans ρ' := RingEquiv.ext fun f => (hc f).symm
  rw [e, one_mul, ← mul_one s] at h5
  refine mv_cancel X m hm τ ρ' 1 s hτ hρ' u v P Q Q' hP hQ ?_ _ h1 h5
  rw [hc, hc]; exact hQ'
end UpperTheory.V.Z.Kato.Sym
end
end

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Sym
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}
open Classical
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution : PIsog := by
  intro Ω _ _ _ ε X m c d k M _ _ hm hc hd hc6 hd6 hL t w' w ht hw' hw
  haveI : NeZero (k * M) := ⟨mul_ne_zero (NeZero.ne k) (NeZero.ne M)⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hcM : Nat.Coprime c M := hL.2.1.coprime_mul_left_right
  have hdM : Nat.Coprime d M := hL.2.2.coprime_mul_left_right
  have RB := rowB Ω M hM
  have RB' := rowB Ω (k * M) hL.1
  have AB := admB Ω ε X
  have GD := galDg Ω ε X k hk
  have Sc := sgB Ω ε X c M hc hc6 hM hcM
  have Sd := sgB Ω ε X d M hd hd6 hM hdM
  have Sc' := sgB Ω ε X c (k * M) hc hc6 hL.1 hL.2.1
  have Sd' := sgB Ω ε X d (k * M) hd hd6 hL.1 hL.2.2
  let fib : Row M → Finset (Row (k * M)) := fun x => Finset.univ.filter (fun x' => x' 0 = up k M x 0 ∧ dn k M x' 1 = x 1)
  have mf : ∀ x x', x' ∈ fib x ↔ InF k M x x' := fun x x' => by simp only [fib, InF, Finset.mem_filter, Finset.mem_univ, true_and]
  have ne : ∀ x, (fib x).Nonempty := fun x => (inF_ex k M x).imp fun x' h => (mf x x').2 h
  have ok : ∀ x y, Ok x y → ∀ i ∈ fib x, ∀ j ∈ fib y, Ok i j := fun x y h i hi j hj =>
    ⟨inF_two k M x i ((mf _ _).1 hi) h.1, inF_two k M y j ((mf _ _).1 hj) h.2⟩
  have nzc : ∀ x y, Ok x y → ∀ i ∈ fib x, i ≠ 0 := fun x y h i hi =>
    (RB'.2.1 _ _ (ok x y h i hi _ (ne y).choose_spec)).1
  have nzd : ∀ x y, Ok x y → ∀ j ∈ fib y, j ≠ 0 := fun x y h j hj =>
    (RB'.2.1 _ _ (ok x y h _ (ne x).choose_spec j hj)).2.1
  have T' := fun (x y : Row M) (h : Ok x y) i (hi : i ∈ fib x) j (hj : j ∈ fib y) =>
    ht _ _ (Sc' i (nzc x y h i hi)).1 (Sd' j (nzd x y h j hj)).1
  have T := fun (x y : Row M) (h : Ok x y) => ht _ _ (Sc x (RB.2.1 x y h).1).1 (Sd y (RB.2.1 x y h).2.1).1
  have gg : ∀ (N : ℕ) (hN : 0 < N) (s : Ω ≃ₐ[ℚ] Ω) (x : Row N), gr N s (gr N s⁻¹ x) = x ∧ gr N s⁻¹ (gr N s x) = x :=
    fun N hN s x => by
      have H := (rowB Ω N hN).1
      exact ⟨by rw [← (H _ _ x).1, mul_inv_cancel, (H 1 1 x).2], by rw [← (H _ _ x).1, inv_mul_cancel, (H 1 1 x).2]⟩
  have bg : ∀ (s : Ω ≃ₐ[ℚ] Ω) (x : Row M), Set.BijOn (gr (k * M) s⁻¹) (fib x) (fib (gr M s⁻¹ x)) := fun s x => by
    refine Set.InvOn.bijOn (f' := gr (k * M) s) ⟨fun i _ => (gg _ hL.1 s i).1, fun i _ => (gg _ hL.1 s i).2⟩
      (fun i hi => (mf _ _).2 (inF_gr k M _ x i ((mf _ _).1 hi))) fun i hi => (mf _ _).2 ?_
    have := inF_gr k M s _ i ((mf _ _).1 hi)
    rwa [(gg M hM s x).1] at this
  have rr : ∀ (N : ℕ) (γ : SL(2, ℤ)) (x : Row N), rt (rt x γ) γ⁻¹ = x ∧ rt (rt x γ⁻¹) γ = x := fun N γ x =>
    ⟨by rw [rt_rt, mul_inv_cancel, rt_id], by rw [rt_rt, inv_mul_cancel, rt_id]⟩
  have br : ∀ γ γ' : SL(2, ℤ),
      !![(k : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * !![(k : ℤ), 0; 0, 1] →
      ∀ x : Row M, Set.BijOn (fun i : Row (k * M) => rt i γ⁻¹) (fib (rt x γ') : Set (Row (k * M))) (fib x : Set (Row (k * M))) := fun γ γ' hg x => by
    refine Set.InvOn.bijOn (s := (fib (rt x γ') : Set (Row (k * M)))) (t := (fib x : Set (Row (k * M)))) (f' := fun i => rt i γ) ⟨fun i _ => (rr _ γ i).2, fun i _ => (rr _ γ i).1⟩
      (fun i hi => ?_) fun i hi => ?_
    · refine (mf _ _).2 ?_
      have := inF_rt k M _ _ (rel_inv k γ γ' hg) _ i ((mf _ _).1 hi)
      rwa [(rr M γ' x).1] at this
    · exact (mf (rt x γ') (rt i γ)).2 (inF_rt k M γ γ' hg x i ((mf x i).1 hi))
  have hR : ∀ x y : Row M, ∃ R : Pt X m, Ok x y →
      IsSum X m (fib x) (fib y) (fun i j => t (sg X c (k * M) i) (sg X d (k * M) j)) R ∧
      IsPt X m (slR X (dg k) (sg X c M x)) (slR X (dg k) (sg X d M y)) R := fun x y => by
    by_cases h : Ok x y
    · have S := sumB Ω ε X m hm _ _ (fib x) (fib y) (sg X c (k * M)) (sg X d (k * M)) _ (ne x) (ne y)
        fun i hi j hj => (T' x y h i hi j hj).1
      obtain ⟨R, hR⟩ := S.1
      have h2 := S.2 R hR
      have e1 := sgIsog Ω ε X c k M hc hc6 hL.2.1 x (RB.2.1 x y h).1
      have e2 := sgIsog Ω ε X d k M hd hd6 hL.2.2 y (RB.2.1 x y h).2.1
      refine ⟨R, fun _ => ⟨hR, ?_⟩⟩
      convert h2 using 1
      · exact e1.symm.trans (by congr)
      · exact e2.symm.trans (by congr)
    · exact ⟨t 1 1, fun h' => absurd h' h⟩
  choose R hR using hR
  have hQ : ∀ x y : Row M, ∃ Q : Pt X m, Ok x y →
      IsPt X m (slR X (dg k) (sg X c M x)) (slR X (dg k) (sg X d M y)) Q ∧
      Mv X m (slR X (dg k)) 1 (t (sg X c M x) (sg X d M y)) Q 1 := fun x y => by
    by_cases h : Ok x y
    · obtain ⟨Q, hQ⟩ := (mvEx Ω ε X m hm _ _ (AB.1 (dg k)) _ _ _ (T x y h).1).2.1
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨t 1 1, fun h' => absurd h' h⟩
  choose Q hQ using hQ
  obtain ⟨a, ha, hb⟩ := cmp Ω ε X m M hm hM (fun x => slR X (dg k) (sg X c M x)) (fun y => slR X (dg k) (sg X d M y)) R Q
    (fun s => pushH X k M (w' s)) (fun s x y => slU X (toGQ !![(k : ℤ), 0; 0, 1]) (w s x y))
    (fun x y h => ⟨(hR x y h).2, (hQ x y h).1⟩) (fun s x y h => by
      have h0 := (RB.2.1 x y h).2.2.1 s⁻¹
      have eu : X.gal s (sg X c M (gr M s⁻¹ x)) = sg X c M x := by
        rw [(Sc _ (RB.2.1 _ _ h0).1).2.2.1, (gg M hM s x).1]
      have ev : X.gal s (sg X d M (gr M s⁻¹ y)) = sg X d M y := by
        rw [(Sd _ (RB.2.1 _ _ h0).2.1).2.2.1, (gg M hM s y).1]
      refine ⟨(GD.1 s _).trans (congrArg _ eu), (GD.1 s _).trans (congrArg _ ev), ?_, ?_⟩
      · have := sumMv Ω ε X m hm _ _ _ (fib x) _ (fib y) (sg X c (k * M)) (sg X c (k * M)) (sg X d (k * M)) (sg X d (k * M))
          _ _ _ _ _ _ (X.gal s) s (AB.2.1 s) (ne _) (ne _) (bg s x) (bg s y)
          (fun i hi j hj => (T' _ _ h0 i hi j hj).1) (fun i hi j hj => (T' _ _ h i hi j hj).1)
          (fun i hi => by rw [(Sc' _ (nzc _ _ h0 _ ((bg s x).mapsTo hi))).2.2.1, (gg _ hL.1 s i).1])
          (fun i hi => by rw [(Sd' _ (nzd _ _ h0 _ ((bg s y).mapsTo hi))).2.2.1, (gg _ hL.1 s i).1])
          (hR _ _ h0).1 (hR _ _ h).1 (w' s) (fun i hi j hj => (hw' s i j (ok x y h i hi j hj)).2)
        convert this using 1
        simp only [pushH, fib]
      · exact mv_swap X m hm (slR X (dg k)) (X.gal s) (X.gal s) s (AB.1 _) (AB.2.1 s) (AB.2.1 s) (GD.1 s) _ _ _ _ eu ev
          _ _ _ _ (T _ _ h0).1 (T _ _ h).1 (hQ _ _ h0).1 (hQ _ _ h).1 (hQ _ _ h0).2 (hQ _ _ h).2 _ (hw s x y h).2)
  refine ⟨a, fun x y h => ⟨(hb x y h).1, fun γ γ' hg => ?_⟩, ha⟩
  have h1 := (RB.2.1 x y h).2.2.2 γ'
  have eu := (Sc x (RB.2.1 x y h).1).2.1 γ'
  have ev := (Sd y (RB.2.1 x y h).2.1).2.1 γ'
  refine (hb x y h).2 (slR X (ofSL γ)) _ _ (AB.1 _) h1 ((GD.2.1 γ γ' hg _).trans (congrArg _ eu))
    ((GD.2.1 γ γ' hg _).trans (congrArg _ ev)) ?_ ?_
  · have ei : ∀ i ∈ fib (rt x γ'), sg X c (k * M) i = X.sl (ofSL γ) (sg X c (k * M) (rt i γ⁻¹)) := fun i hi => by
      rw [(Sc' _ (nzc _ _ h _ ((br γ γ' hg x).mapsTo hi))).2.1, (rr _ γ i).2]
    have ej : ∀ i ∈ fib (rt y γ'), sg X d (k * M) i = X.sl (ofSL γ) (sg X d (k * M) (rt i γ⁻¹)) := fun i hi => by
      rw [(Sd' _ (nzd _ _ h _ ((br γ γ' hg y).mapsTo hi))).2.1, (rr _ γ i).2]
    have := sumMv Ω ε X m hm _ _ (fib x) _ (fib y) _ (sg X c (k * M)) (sg X c (k * M)) (sg X d (k * M)) (sg X d (k * M))
      _ _ _ _ _ _ (slR X (ofSL γ)) 1 (AB.1 _) (ne _) (ne _) (br γ γ' hg x) (br γ γ' hg y)
      (fun i hi j hj => (T' _ _ h i hi j hj).1) (fun i hi j hj => (T' _ _ h1 i hi j hj).1) ei ej
      (hR _ _ h).1 (hR _ _ h1).1 (fun _ _ => 1) (fun i hi j hj => by
        have := (T' _ _ h _ ((br γ γ' hg x).mapsTo hi) _ ((br γ γ' hg y).mapsTo hj)).2 γ
        rwa [← ei i hi, ← ej j hj] at this)
    simpa only [Finset.prod_const_one] using this
  · have h3 := (T x y h).2 γ'
    rw [eu, ev] at h3
    have := mv_swap X m hm (slR X (dg k)) (slR X (ofSL γ')) (slR X (ofSL γ)) 1 (AB.1 _) (AB.1 _) (AB.1 _) (GD.2.1 γ γ' hg)
      _ _ _ _ eu ev _ _ _ _ (T _ _ h).1 (T _ _ h1).1 (hQ _ _ h).1 (hQ _ _ h1).1 (hQ _ _ h).2 (hQ _ _ h1).2 _ h3
    rwa [map_one] at this
end UpperTheory.V.Z.Kato.Sym
