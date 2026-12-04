-- Prove2me | solution 1 for Formalism.L2.AlgTh.xiConn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:23.830004+00:00
-- url     : https://prove2.me/submissions/95a51ac4-1168-472e-a933-cad92a7d171d

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Theorems.hex_d8.hex_62.Thm_P2M_Formalism_L2_AlgTh_XiConnection_herm_smul__524a0a440538
import Theorems.hex_aa.hex_6f.Thm_Formalism_L2_AlgTh_XiConnection_opU_smul_iso
import Theorems.hex_22.hex_34.Thm_Formalism_L2_AlgTh_XiConnection_opU_cmul_sum
import Theorems.hex_b2.hex_2b.Thm_Formalism_L2_AlgTh_XiConnection_isQInt_conj
import Theorems.hex_69.hex_c2.Thm_Formalism_L2_AlgTh_XiConnection_isQInt_natMul
import Theorems.hex_20.hex_a7.Thm_Formalism_L2_AlgTh_XiConnection_conj_ne
import Theorems.hex_8f.hex_95.Thm_Formalism_L2_AlgTh_XiConnection_bezout
import Theorems.hex_3f.hex_42.Thm_Formalism_L2_AlgTh_XiConnection_norm_phase
import Theorems.hex_fd.hex_ac.Thm_Formalism_L2_AlgTh_XiConnection_norm_sign
import Theorems.hex_a6.hex_7c.Thm_Formalism_L2_AlgTh_XiConnection_pow_aux
import Theorems.hex_ca.hex_c0.Thm_Formalism_L2_AlgTh_XiConnection_atMostLine_of
import Theorems.hex_10.hex_3f.Thm_Formalism_L2_AlgTh_XiConnection_ser_eq
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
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
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b1.hex_89.Thm_Formalism_L2_Th1_E_Tor_norm_natCast
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_4b.hex_2c.Thm_Formalism_L2_Th1_F_opUMul
import Theorems.hex_de.hex_bd.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_odd_b
import Theorems.hex_8d.hex_2b.Thm_Formalism_L2_Th1_G_linSubHom_apply
import Theorems.hex_09.hex_a6.Thm_Formalism_L2_Th1_H_CmData_odd_b
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_01.hex_5b.Thm_Formalism_L2_Th1_H_alphaQSemi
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
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv
  dualLat linSubst relIdx)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open XiConnection
namespace Formalism.L2.AlgTh
theorem _root_.solution (h1 : EtLoc) (h2 : ScalarConst) (h3 : XiSwap) : XiConn := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hcm n _ _ h Λ hHerm hPos hLat hSD hSt θ hθ p _ hp2 hpd ι hIC hLN π hπ hππ hπ1
    Sa Sb hSa hSb Ψ hΨ κx _ r t N hr hN hpN hNt J _ v hv ν _ A hA
  by_cases hθ0 : θ = 0
  · subst hθ0
    have e : (fun z => ∑ k, r k * opU (matH h) (t k)
        (xiG (matH h) (alphaQ (Real.sqrt dK / 2) (matH h)) 0 (p ^ Fintype.card n) Ψ Sa Sb) z) =
        fun _ => (0 : ℂ) := by
      funext z
      simp [xiG, opU]
    have e0 : taylorMv (fun _ : n → ℂ => (0 : ℂ)) = 0 := by
      have := (Formalism.L2.Th1.H.taylorMvLinear n (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) analyticAt_const
        analyticAt_const).2 0
      simpa using this
    unfold serLin
    rw [e, e0, map_zero, ← Formalism.L2.Th1.G.linSubHom_apply, map_zero]
    intro κ
    simp
  have hp : p.Prime := Fact.out
  have hb := TensorIntegralTorsion.odd_b hcm
  have hQ : ∀ a : ℂ, IsQInt dK a → ∀ x ∈ Λ, a • x ∈ Λ := fun a ha x hx =>
    TensorIntegralTorsion.qint_smul_mem Λ b₀ dK hb hSt a ha x hx
  have hπΛ := hQ π hπ
  have hπcΛ := hQ (conj π) (isQInt_conj hπ)
  have hπ0 : π ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hππ; exact hp.ne_zero (by exact_mod_cast hππ.symm)
  have hπc0 : conj π ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hππ; exact hp.ne_zero (by exact_mod_cast hππ.symm)
  have hne := conj_ne hdK hp π hπ hππ
  have hbez := bezout Λ hp hp2 hpd π hπ hππ hπcΛ
  have hsemi : Formalism.L2.Th1.H.IsSemiChar (matH h) Λ (alphaQ (Real.sqrt dK / 2) (matH h)) :=
    (Formalism.L2.Th1.H.alphaQSemi (n → ℂ) (matH h) hHerm b₀ dK hb Λ (le_of_eq hSD.symm) hSt).2.2
  have hline := atMostLine_of a₀ b₀ c₀ dK ha hdK lam hlam hcm n h Λ hSD hSt θ hθ hθ0 p ι hLN
  obtain ⟨hcard, c, hc8, hscal⟩ := h2 dK n h Λ hHerm hPos hLat hSD hsemi hline p hp π hππ hne hπΛ hπcΛ hbez
    Sa hSa θ hθ hθ0
  have hsq0 : ((Real.sqrt ((p : ℝ) ^ Fintype.card n) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt ((p : ℝ) ^ Fintype.card n) :=
      Real.sqrt_pos.2 (pow_pos (by exact_mod_cast hp.pos) _)
    exact_mod_cast this.ne'
  have hsq2 : ((Real.sqrt ((p : ℝ) ^ Fintype.card n) : ℝ) : ℂ) ^ 2 = (p : ℂ) ^ Fintype.card n := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hc8
    exact (pow_ne_zero _ (div_ne_zero hπc0 hπ0)) hc8.symm
  have hswap := h3 dK n h Λ hHerm hSD hsemi (p ^ Fintype.card n) (pow_pos hp.pos _) π hπ0 hπΛ hπcΛ Sa Sb hSa hSb
    θ hθ _ (mul_ne_zero hc0 (inv_ne_zero hsq0)) hscal Ψ
  set D : ℂ := c * ((Real.sqrt ((p : ℝ) ^ Fintype.card n) : ℝ) : ℂ)⁻¹ * ((p ^ Fintype.card n : ℕ) : ℂ) with hD_def
  have hD8 : D ^ 8 = (conj π) ^ (8 * Fintype.card n) := by
    have e1 : D ^ 8 = c ^ 8 * (((((Real.sqrt ((p : ℝ) ^ Fintype.card n) : ℝ) : ℂ)) ^ 2) ^ 4)⁻¹ *
        ((p : ℂ) ^ Fintype.card n) ^ 8 := by
      rw [hD_def]; push_cast; ring
    rw [e1, hc8, hsq2, ← hππ]
    rw [pow_mul', pow_mul', div_pow, mul_pow]
    exact pow_aux _ _ (pow_ne_zero _ hπ0) (pow_ne_zero _ hπc0)
  have hDn : ‖ι D‖ = 1 := by
    have h8 : ‖ι D‖ ^ 8 = 1 := by rw [← norm_pow, ← map_pow, hD8, map_pow, norm_pow, hπ1, one_pow]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h8
  set s : ℂ := π / conj π with hs_def
  have hs : s * conj s = 1 := by rw [hs_def, map_div₀, Complex.conj_conj]; field_simp

  have hSbΛ : ∀ b ∈ Sb, b ∈ Λ := hSb.1
  obtain ⟨pt, hpt⟩ : ∃ pt : κx × Sb → n → ℂ, ∀ kb, pt kb = s • (t kb.1 + (kb.2 : n → ℂ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨co, hco⟩ : ∃ co : κx × Sb → ℂ, ∀ kb, co kb = r kb.1 * D⁻¹ * Ψ kb.2 *
      alphaQ (Real.sqrt dK / 2) (matH h) kb.2 *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE (matH h) (s • t kb.1) (s • (kb.2 : n → ℂ)) : ℂ)) :=
    ⟨_, fun _ => rfl⟩
  have hfun : (fun z => ∑ k, r k * opU (matH h) (t k)
      (xiG (matH h) (alphaQ (Real.sqrt dK / 2) (matH h)) θ (p ^ Fintype.card n) Ψ Sa Sb) z) =
      fun z => ∑ kb ∈ (Finset.univ : Finset (κx × Sb)), co kb * opU (matH h) (pt kb) θ (s • z) := by
    funext z
    have hk : ∀ k, opU (matH h) (t k)
        (xiG (matH h) (alphaQ (Real.sqrt dK / 2) (matH h)) θ (p ^ Fintype.card n) Ψ Sa Sb) z =
        D⁻¹ * ∑ b ∈ Sb, (Ψ b * alphaQ (Real.sqrt dK / 2) (matH h) b) *
          (Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE (matH h) (s • t k) (s • b) : ℂ)) *
            opU (matH h) (s • t k + s • b) θ (s • z)) := by
      intro k
      have e1 := opU_smul_iso (matH h) s hs
        (fun w => D⁻¹ * ∑ b ∈ Sb, (Ψ b * alphaQ (Real.sqrt dK / 2) (matH h) b) * opU (matH h) (s • b) θ w) (t k) z
      have e2 := opU_cmul_sum (matH h) (s • t k) D⁻¹ Sb (fun b => Ψ b * alphaQ (Real.sqrt dK / 2) (matH h) b)
        (fun b => opU (matH h) (s • b) θ) (s • z)
      rw [show xiG (matH h) (alphaQ (Real.sqrt dK / 2) (matH h)) θ (p ^ Fintype.card n) Ψ Sa Sb =
          fun v => D⁻¹ * ∑ b ∈ Sb, (Ψ b * alphaQ (Real.sqrt dK / 2) (matH h) b) *
            opU (matH h) (s • b) θ (s • v) from funext hswap]
      refine e1.trans (e2.trans ?_)
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Formalism.L2.Th1.H.opUMul (n → ℂ) (matH h) hHerm (s • t k) (s • b) θ (s • z)]
    simp only [hk]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hco, hpt]
    rw [← Finset.sum_coe_sort Sb, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_add]
    ring
  have hser := ser_eq ι h θ hθ.1 _ r t co pt s hfun v A
  have hNp : ‖((N * p : ℕ) : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ := by
    push_cast; rw [norm_mul, LocalJetRescaling.norm_natCast p hpN, one_mul]
  have hπn : ‖ι π‖ = ‖(p : ℂ_[p])‖ := by
    have e := congrArg (fun x => ‖ι x‖) hππ
    simp only [map_mul, norm_mul, map_natCast, hπ1, mul_one] at e
    exact e
  have hsn : ‖ι s‖ = ‖(p : ℂ_[p])‖ := by rw [hs_def, map_div₀, norm_div, hπ1, div_one, hπn]
  have hNb : ∀ kb : κx × Sb, (N : ℂ) • t kb.1 + (N : ℂ) • (kb.2 : n → ℂ) ∈ Λ := fun kb =>
    Λ.add_mem (hNt kb.1) (by rw [Nat.cast_smul_eq_nsmul]; exact Λ.nsmul_mem (hSbΛ _ kb.2.2) N)
  have hαt : ∀ kb, ((N : ℂ) * conj π) • pt kb ∈ Λ := by
    intro kb
    have e : (N : ℂ) * conj π * s = π * N := by rw [hs_def]; field_simp
    rw [hpt, smul_smul, e, mul_smul, smul_add]
    exact hπΛ _ (hNb kb)
  have hMt : ∀ kb, ((N * p : ℕ) : ℂ) • pt kb ∈ Λ := by
    intro kb
    have e : ((N * p : ℕ) : ℂ) * s = π * (π * N) := by
      rw [hs_def]; push_cast; rw [← hππ]; field_simp
    rw [hpt, smul_smul, e, mul_smul, mul_smul, smul_add]
    exact hπΛ _ (hπΛ _ (hNb kb))
  have hr' : ∀ kb, ‖ι (co kb)‖ ≤ 1 := by
    intro kb
    have hα1 : ‖ι (alphaQ (Real.sqrt dK / 2) (matH h) kb.2)‖ = 1 :=
      norm_sign ι _ (hsemi.1 _ (hSbΛ _ kb.2.2))
    obtain ⟨m, hm⟩ : ∃ m : ℤ, altE (matH h) ((N : ℂ) • t kb.1) (kb.2 : n → ℂ) = m := by
      have hx : (N : ℂ) • t kb.1 ∈ dualLat (matH h) Λ := by rw [hSD]; exact hNt kb.1
      exact hx _ (hSbΛ _ kb.2.2)
    have hy : (N : ℝ) * altE (matH h) (s • t kb.1) (s • (kb.2 : n → ℂ)) = m := by
      rw [← hm]
      unfold altE
      rw [herm_smul' (matH h) s hs]
      simp
    have hζ1 := norm_phase ι _ N hN m hy
    have e : ‖ι (co kb)‖ = ‖ι (r kb.1)‖ * ‖ι (Ψ kb.2)‖ := by
      rw [hco]
      simp only [map_mul, norm_mul, map_inv₀, norm_inv, hDn, hα1, hζ1, inv_one, mul_one]
    rw [e]
    exact mul_le_one₀ (hr _) (norm_nonneg _) (hΨ _ kb.2.2)
  have hunit : ‖ι ((N : ℂ) * conj π)‖ = 1 := by
    rw [map_mul, norm_mul, map_natCast, LocalJetRescaling.norm_natCast p hpN, hπ1, one_mul]
  have hA' : ∀ j x, ‖ι s * A j x‖ ≤ ‖((N * p : ℕ) : ℂ_[p])‖ := fun j x => by
    rw [norm_mul, hsn, hNp]; exact mul_le_of_le_one_right (norm_nonneg _) (hA j x)
  have hE := h1 a₀ b₀ c₀ dK ha hdK lam hlam hcm n h Λ hSD hSt θ hθ p hp2 hpd ι hIC hLN (κx × Sb)
    (fun kb => ι (co kb)) pt ((N : ℂ) * conj π) (N * p) hr' (isQInt_natMul N (isQInt_conj hπ)) hunit
    (Nat.mul_pos hN hp.pos) hαt hMt J v hv ν (fun j x => ι s * A j x) hA'
  rw [hser]
  exact hE.1
end Formalism.L2.AlgTh
