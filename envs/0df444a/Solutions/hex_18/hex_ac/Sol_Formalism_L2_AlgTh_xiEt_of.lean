-- Prove2me | solution 1 for Formalism.L2.AlgTh.xiEt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:40.433472+00:00
-- url     : https://prove2.me/submissions/a1ee7660-c990-48fc-b93b-501902177938

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Theorems.hex_0b.hex_9c.Thm_Formalism_L2_AlgTh_XiTorsion_herm_smul
import Theorems.hex_fc.hex_37.Thm_Formalism_L2_AlgTh_XiTorsion_opU_cmul
import Theorems.hex_94.hex_34.Thm_Formalism_L2_AlgTh_XiTorsion_opU_fsum
import Theorems.hex_80.hex_4c.Thm_Formalism_L2_AlgTh_XiTorsion_mem_cLat
import Theorems.hex_3d.hex_4d.Thm_Formalism_L2_AlgTh_XiTorsion_altE_int
import Theorems.hex_73.hex_48.Thm_Formalism_L2_AlgTh_XiTorsion_altE_smul_right
import Theorems.hex_90.hex_04.Thm_Formalism_L2_AlgTh_XiTorsion_altE_smul_left
import Theorems.hex_83.hex_b5.Thm_Formalism_L2_AlgTh_XiTorsion_q_int
import Theorems.hex_0a.hex_a2.Thm_Formalism_L2_AlgTh_XiTorsion_qint_conj
import Theorems.hex_1c.hex_6f.Thm_Formalism_L2_AlgTh_XiTorsion_norm_exp_piI
import Theorems.hex_a7.hex_ef.Thm_Formalism_L2_AlgTh_XiTorsion_norm_pi_one
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_34.hex_d2.Thm_Formalism_L2_AlgTh_LocalJetRescaling_norm_natCast
import Theorems.hex_43.hex_73.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_odd_b
import Theorems.hex_53.hex_99.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_qint_smul_mem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_b1.hex_89.Thm_Formalism_L2_Th1_E_Tor_norm_natCast
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_4b.hex_2c.Thm_Formalism_L2_Th1_F_opUMul
import Theorems.hex_de.hex_bd.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_odd_b
import Theorems.hex_8d.hex_2b.Thm_Formalism_L2_Th1_G_linSubHom_apply
import Theorems.hex_ab.hex_04.Thm_Formalism_L2_Th1_G_linSub_C
import Theorems.hex_09.hex_a6.Thm_Formalism_L2_Th1_H_CmData_odd_b
import Theorems.hex_63.hex_40.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_taylorMv_sum
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_62.hex_e6.Thm_Formalism_L2_Th1_H_opUAnalytic
import Theorems.hex_a5.hex_a8.Thm_Formalism_L2_Th1_H_opUMul
import Theorems.hex_fc.hex_d9.Thm_Formalism_L2_Th1_H_taylorMvLinear
import Theorems.hex_74.hex_b9.Thm_Formalism_L2_Th1_Top_HAux_odd_b
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv qOf
  dualLat)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace Formalism.L2.AlgTh
theorem _root_.solution (hE : EtLoc) : XiEt := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hOK n _ _ h Λ hH _ _ hsd hSt θ hθ p _ hp2 hpd ι hInt hLoc π hπq hpp hlt
    Sa Sb hSa hSb Ψ hΨ κx _ r t N hr hN hpN ht J _ v hv ν _ A hA
  classical
  have hp : p.Prime := Fact.out
  have hΛq : ∀ β : ℂ, IsQInt dK β → ∀ x ∈ Λ, β • x ∈ Λ :=
    TensorIntegralTorsion.qint_smul_mem Λ b₀ dK (TensorIntegralTorsion.odd_b hOK) hSt
  have hnat : ∀ m : ℕ, IsQInt dK (m : ℂ) := fun m => ⟨m, 0, by simp⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hπ0 : π ≠ 0 := by rintro rfl; rw [zero_mul] at hpp; exact hp0 hpp.symm
  have hπ'0 : conj π ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hcq : IsQInt dK (conj π) := XiTorsion.qint_conj dK π hπq
  have hs1 : (conj π / π) * conj (conj π / π) = 1 := by
    rw [map_div₀, Complex.conj_conj]; field_simp
  have hSa' : ∀ a ∈ Sa, ∃ l ∈ Λ, a = (conj π / π) • l := fun a ha => XiTorsion.mem_cLat (hSa.1 a ha)
  have hpa : ∀ a ∈ Sa, (p : ℂ) • a ∈ Λ := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := hSa' a ha
    have e : (p : ℂ) • (conj π / π) • l = conj π • conj π • l := by
      rw [smul_smul, smul_smul, ← hpp]; congr 1; field_simp
    rw [e]; exact hΛq _ hcq _ (hΛq _ hcq _ hl)
  have hπa : ∀ a ∈ Sa, π • a ∈ Λ := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := hSa' a ha
    have e : π • (conj π / π) • l = conj π • l := by
      rw [smul_smul]; congr 1; field_simp
    rw [e]; exact hΛq _ hcq _ hl

  let cc : κx × Sa → ℂ := fun x => r x.1 *
    (xiHat (matH h) (p ^ Fintype.card n) Ψ Sb x.2 * alphaQ (Real.sqrt dK / 2) (matH h) x.2) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE (matH h) (t x.1) x.2 : ℂ))
  let r' : κx × Sa → ℂ_[p] := fun x => (p : ℂ_[p]) ^ Fintype.card n * ι (cc x)
  let t' : κx × Sa → n → ℂ := fun x => t x.1 + x.2
  have hxG : xiG (matH h) (alphaQ (Real.sqrt dK / 2) (matH h)) θ (p ^ Fintype.card n) Ψ Sa Sb =
      fun v => ∑ a ∈ Sa, (xiHat (matH h) (p ^ Fintype.card n) Ψ Sb a * alphaQ (Real.sqrt dK / 2) (matH h) a) *
        opU (matH h) a θ v := by
    funext v; rfl
  have hfun : (fun z => ∑ k, r k * opU (matH h) (t k)
      (xiG (matH h) (alphaQ (Real.sqrt dK / 2) (matH h)) θ (p ^ Fintype.card n) Ψ Sa Sb) z) =
      fun z => ∑ x ∈ (Finset.univ : Finset (κx × Sa)), cc x * opU (matH h) (t' x) θ z := by
    funext z
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hxG, XiTorsion.opU_fsum, Finset.mul_sum]
    symm
    refine (Finset.sum_coe_sort Sa (fun a => r k *
      (xiHat (matH h) (p ^ Fintype.card n) Ψ Sb a * alphaQ (Real.sqrt dK / 2) (matH h) a) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE (matH h) (t k) a : ℂ)) * opU (matH h) (t k + a) θ z)).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [XiTorsion.opU_cmul, Formalism.L2.Th1.H.opUMul _ (matH h) hH]
    ring
  have hT := (Formalism.L2.Th1.H.FormalGroupLawNegation.taylorMv_sum Formalism.L2.Th1.H.taylorMvLinear (Finset.univ : Finset (κx × Sa)) cc
    (fun x => opU (matH h) (t' x) θ)
    fun x => Formalism.L2.Th1.H.opUAnalytic _ (matH h) (t' x) θ hθ.1 0 (Set.mem_univ _)).2
  have hser : MvPowerSeries.C ((p : ℂ_[p]) ^ Fintype.card n) *
      serLin ι h (xiG (matH h) (alphaQ (Real.sqrt dK / 2) (matH h)) θ (p ^ Fintype.card n) Ψ Sa Sb) r t
        (frameM (ι : ℂ →+* ℂ_[p]) v A) =
      thetaLin (ι : ℂ →+* ℂ_[p]) h θ r' t' (frameM (ι : ℂ →+* ℂ_[p]) v A) := by
    unfold serLin thetaLin
    rw [hfun, hT, map_sum, ← Formalism.L2.Th1.G.linSubHom_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, MvPowerSeries.map_C, map_mul, Formalism.L2.Th1.G.linSubHom_apply, Formalism.L2.Th1.G.linSubHom_apply,
      Formalism.L2.Th1.G.linSub_C, ← mul_assoc, ← map_mul]
    rfl
  rw [hser]

  have hxh : ∀ a ∈ Sa, ‖ι ((p : ℂ) ^ Fintype.card n * xiHat (matH h) (p ^ Fintype.card n) Ψ Sb a)‖ ≤ 1 := by
    intro a ha
    have e : (p : ℂ) ^ Fintype.card n * xiHat (matH h) (p ^ Fintype.card n) Ψ Sb a =
        ∑ b ∈ Sb, Ψ b * Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE (matH h) b a : ℂ)) := by
      unfold xiHat; push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]
    rw [e, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b hb => ?_
    obtain ⟨m, hm⟩ := XiTorsion.altE_int hsd (hSb.1 b hb) (hpa a ha)
    rw [XiTorsion.altE_smul_right] at hm
    have e2 : Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE (matH h) b a : ℂ)) =
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((-2 * altE (matH h) b a : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [map_mul, norm_mul, e2, XiTorsion.norm_exp_piI ι _ p hp.pos (-2 * m) (by push_cast; linear_combination -2 * hm),
      mul_one]
    exact hΨ b hb
  have hr' : ∀ x, ‖r' x‖ ≤ 1 := by
    rintro ⟨k, a, haS⟩
    obtain ⟨l, hl, hal⟩ := hSa' a haS
    have h3 : ‖ι (alphaQ (Real.sqrt dK / 2) (matH h) a)‖ = 1 := by
      have e : alphaQ (Real.sqrt dK / 2) (matH h) a = alphaQ (Real.sqrt dK / 2) (matH h) l := by
        unfold alphaQ qOf; rw [hal, XiTorsion.herm_smul _ _ hs1]
      obtain ⟨m, hm⟩ := XiTorsion.q_int (matH h) hH hsd dK hl (hΛq _ ⟨0, 1, by simp⟩ l hl)
      rw [e]; unfold alphaQ; rw [hm]
      exact XiTorsion.norm_exp_piI ι _ 1 one_pos m (by simp)
    have h4 : ‖ι (Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE (matH h) (t k) a : ℂ)))‖ = 1 := by
      obtain ⟨m, hm⟩ := XiTorsion.altE_int hsd (ht k) (hpa a haS)
      rw [XiTorsion.altE_smul_left, XiTorsion.altE_smul_right] at hm
      have e2 : Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE (matH h) (t k) a : ℂ)) =
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((-altE (matH h) (t k) a : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [e2]
      exact XiTorsion.norm_exp_piI ι _ (N * p) (Nat.mul_pos hN hp.pos) (-m)
        (by push_cast; linear_combination -hm)
    have e : r' (k, ⟨a, haS⟩) = ι (r k) * ι ((p : ℂ) ^ Fintype.card n * xiHat (matH h) (p ^ Fintype.card n) Ψ Sb a) *
        ι (alphaQ (Real.sqrt dK / 2) (matH h) a) *
        ι (Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE (matH h) (t k) a : ℂ))) := by
      simp only [r', cc, map_mul, map_pow, map_natCast]; ring
    rw [e, norm_mul, norm_mul, norm_mul, h3, h4, mul_one, mul_one]
    exact mul_le_one₀ (hr k) (norm_nonneg _) (hxh a haS)
  have hαq : IsQInt dK ((N : ℂ) * π) := by
    obtain ⟨m, k, hm⟩ := hπq
    exact ⟨N * m, N * k, by rw [hm]; push_cast; ring⟩
  have hαn : ‖ι ((N : ℂ) * π)‖ = 1 := by
    rw [map_mul, map_natCast, norm_mul, LocalJetRescaling.norm_natCast p hpN, one_mul]
    exact XiTorsion.norm_pi_one dK hp2 hpd ι π hπq hpp hlt
  have hαt : ∀ x, ((N : ℂ) * π) • t' x ∈ Λ := by
    rintro ⟨k, a, haS⟩
    show ((N : ℂ) * π) • (t k + a) ∈ Λ
    rw [smul_add]
    refine Λ.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact hΛq π hπq _ (ht k)
    · rw [mul_smul]; exact hΛq _ (hnat N) _ (hπa a haS)
  have hMt : ∀ x, ((N * p : ℕ) : ℂ) • t' x ∈ Λ := by
    rintro ⟨k, a, haS⟩
    show ((N * p : ℕ) : ℂ) • (t k + a) ∈ Λ
    rw [smul_add, Nat.cast_mul]
    refine Λ.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact hΛq _ (hnat p) _ (ht k)
    · rw [mul_smul]; exact hΛq _ (hnat N) _ (hpa a haS)
  have hA' : ∀ j x, ‖A j x‖ ≤ ‖((N * p : ℕ) : ℂ_[p])‖ := by
    intro j x
    rw [Nat.cast_mul, norm_mul, LocalJetRescaling.norm_natCast p hpN, one_mul]
    exact hA j x
  exact (hE a₀ b₀ c₀ dK ha hdK lam hlam hOK n h Λ hsd hSt θ hθ p hp2 hpd ι hInt hLoc (κx × Sa) r' t'
    ((N : ℂ) * π) (N * p) hr' hαq hαn (Nat.mul_pos hN hp.pos) hαt hMt J v hv ν A hA').1
end Formalism.L2.AlgTh
