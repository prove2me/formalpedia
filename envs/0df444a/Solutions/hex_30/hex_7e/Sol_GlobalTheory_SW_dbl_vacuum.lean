-- Prove2me | solution 1 for GlobalTheory.SW.dbl_vacuum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:50:17.322152+00:00
-- url     : https://prove2.me/submissions/32e8fab7-8ffd-485f-b85d-97004fc4c1fa

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_e0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RelIndexDualSubmoduleInfOfSelfDual
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNormStatement
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Theorems.hex_02.hex_f3.Thm_GlobalTheory_SW_DblVac_phase_eq
import Theorems.hex_a6.hex_8b.Thm_GlobalTheory_SW_DblVac_exp_mul_conj
import Theorems.hex_bc.hex_50.Thm_GlobalTheory_SW_DblVac_ip_of_support
import Theorems.hex_7e.hex_5a.Thm_GlobalTheory_SW_DblVac_unitv_smul
import Theorems.hex_92.hex_62.Thm_P2M_GlobalTheory_SW_DblVac_toCols__dblT_cd83ab68898b
import Theorems.hex_7b.hex_ec.Thm_P2M_GlobalTheory_SW_DblVac_toCols__dblT_4ff517f415b4
import Theorems.hex_bb.hex_47.Thm_GlobalTheory_SW_DblVac_eq_of_law
import Theorems.hex_85.hex_2e.Thm_GlobalTheory_SW_DblVac_ip_conj
import Theorems.hex_71.hex_48.Thm_GlobalTheory_SW_DblVac_ip_dbl
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_ce.hex_8a.Thm_GlobalTheory_SW_DiagSplit_doubled_lattice_split
import Theorems.hex_52.hex_db.Thm_GlobalTheory_SW_TensLat_tens_selfDual_semichar_index
import Theorems.hex_75.hex_25.Thm_GlobalTheory_SW_TensVac_ip_conj
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_T_doubledHermitianTestFunction_spec
import Theorems.hex_7b.hex_f7.Thm_GlobalTheory_T_doubledHermitianTestFunction_zero_and_norm
import Theorems.hex_3a.hex_0f.Thm_GlobalTheory_T_doubledThetaTestFunction_sesquilinear_heisenberg
import Theorems.hex_f8.hex_98.Thm_P2M_GlobalTheory_SW_DblZero_toCols__dblT_397ef3a76a81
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory.SW.DblVac
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ w : E, IsIntegral ℤ w → w + cc w = 1 → ∀ L₁ L₂ : Lt E r, SelfD X L₁ → SelfD X L₂ → ∀ M : ℕ, 0 < M → ∀ v₁ v₂ : TF n g, IsVac X bas w (tens (stdL E n) L₁) v₁ → IsVac X bas w (tens (stdL E n) L₂) v₂ → ∃ (β : Matrix (Fin r) (Fin r) E) (t : ℂ), ccT β = β ∧ ∀ Λ ∈ Vset E n M, ∀ x, dbl X bas idx (unitv (projA X bas w (tens Λ L₁) v₁)) (unitv (projA X bas w (tens Λ L₂) v₂)) x = if x ∈ tens Λ (L₁ ⊔ L₂) then t * cexp (π * I * ((Algebra.trace ℚ E (x * β * ccT x).trace : ℚ) : ℂ)) else 0 := by
  intro E _ _ _ r X g bas idx n hs hn w hw hw1 L₁ L₂ hL₁ hL₂ M hM v₁ v₂ hv₁ hv₂
  obtain ⟨β, hβh, hβ⟩ := GlobalTheory.SW.DiagSplit.doubled_lattice_split E r X w hw hw1 L₁ L₂ hL₁ hL₂
  have hlift : ∀ d ∈ L₁ ⊔ L₂, ∃ y₁ ∈ L₁, ∃ y₂ ∈ L₂,
      Sum.elim y₁ y₂ ᵥ* dblT X = Sum.elim d (d ᵥ* β) :=
    fun d hd => (hβ d (d ᵥ* β)).2 ⟨hd, fun d' _ => ⟨0, by simp⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := GlobalTheory.T.doubledHermitianTestFunction_zero_and_norm E r X g bas idx n hs hn
  have VAC := GlobalTheory.SW.TensVac.vacua E r X g bas idx n hs hn w hw hw1
  have TL := GlobalTheory.SW.TensLat.tens_selfDual_semichar_index E r X g bas idx n hs hn w hw hw1
  have WeylSymmetry := GlobalTheory.T.doubledHermitianTestFunction_spec E r X g bas idx n hs hn
  have D9 := GlobalTheory.T.doubledThetaTestFunction_sesquilinear_heisenberg E r X g bas idx n hs hn
  have hΛ₀ : stdL E n ∈ Vset E n M := GlobalTheory.SW.Base.stdL_mem_Vset n M

  have LAW : ∀ Λ ∈ Vset E n M, ∀ V₁ V₂ : TF n g, IsVac X bas w (tens Λ L₁) V₁ →
      IsVac X bas w (tens Λ L₂) V₂ → ∀ x, dbl X bas idx V₁ V₂ x =
        if x ∈ tens Λ (L₁ ⊔ L₂) then (a * ip V₁ V₂) *
          cexp (π * I * ((Algebra.trace ℚ E (x * β * ccT x).trace : ℚ) : ℂ)) else 0 := by
    intro Λ hΛ V₁ V₂ hV₁ hV₂ x
    have T₁ := TL L₁ hL₁ M Λ hΛ
    have T₂ := TL L₂ hL₂ M Λ hΛ
    rw [← (hab V₁ V₂ hV₁.1 hV₂.1).1]
    refine eq_of_law w hβh hlift Λ T₁.1 T₂.1 T₁.2.1 T₂.2.1 ?_ x
    intro y₁ hy₁ y₂ hy₂
    have s₁ := (GlobalTheory.SW.TensVac.laws idx hs hn y₁ hV₁.1).1
    have s₂ := (GlobalTheory.SW.TensVac.laws idx hs hn y₂ hV₂.1).1
    calc dbl X bas idx V₁ V₂
        = dbl X bas idx (epsW X w y₁ • heisG X bas y₁ V₁) (epsW X w y₂ • heisG X bas y₂ V₂) := by
          rw [hV₁.2.2 y₁ hy₁, hV₂.2.2 y₂ hy₂]
      _ = (epsW X w y₁ * conj (epsW X w y₂)) •
            dbl X bas idx (heisG X bas y₁ V₁) (heisG X bas y₂ V₂) := (D9 _ _ s₁ s₂).2.1 _ _
      _ = _ := by rw [(D9 V₁ V₂ hV₁.1 hV₂.1).2.2 y₁ y₂, toCols₁_dblT, toCols₂_dblT]
  refine ⟨β, a * ip v₁ v₂, hβh, ?_⟩
  intro Λ hΛ x
  obtain ⟨V₁, hV₁⟩ := (VAC L₁ hL₁ M Λ hΛ).1
  obtain ⟨V₂, hV₂⟩ := (VAC L₂ hL₂ M Λ hΛ).1
  have hp₁ : projA X bas w (tens Λ L₁) v₁ = ip v₁ V₁ • V₁ :=
    (VAC L₁ hL₁ M Λ hΛ).2.2.1 v₁ hv₁.1 V₁ hV₁
  have hp₂ : projA X bas w (tens Λ L₂) v₂ = ip v₂ V₂ • V₂ :=
    (VAC L₂ hL₂ M Λ hΛ).2.2.1 v₂ hv₂.1 V₂ hV₂

  have ov₁ := (VAC L₁ hL₁ M (stdL E n) hΛ₀).2.2.2 L₁ hL₁ Λ hΛ v₁ V₁ hv₁ hV₁
  have ov₂ := (VAC L₂ hL₂ M (stdL E n) hΛ₀).2.2.2 L₂ hL₂ Λ hΛ v₂ V₂ hv₂ hV₂
  have ov₀ := (VAC L₁ hL₁ M (stdL E n) hΛ₀).2.2.2 L₂ hL₂ (stdL E n) hΛ₀ v₁ v₂ hv₁ hv₂
  have ovΛ := (VAC L₁ hL₁ M Λ hΛ).2.2.2 L₂ hL₂ Λ hΛ V₁ V₂ hV₁ hV₂
  have ne_of_ov : ∀ {k : ℝ} {z : ℂ}, k * ‖z‖ ^ 2 = 1 → z ≠ 0 := by
    intro k z hk hz
    rw [hz, norm_zero] at hk
    norm_num at hk
  have hc₁ : ip v₁ V₁ ≠ 0 := ne_of_ov ov₁
  have hc₂ : ip v₂ V₂ ≠ 0 := ne_of_ov ov₂
  have htne : a * ip v₁ v₂ ≠ 0 := mul_ne_zero ha (ne_of_ov ov₀)
  have hsne : a * ip V₁ V₂ ≠ 0 := mul_ne_zero ha (ne_of_ov ovΛ)

  have hidx : ((tens Λ L₂).relIndex (tens Λ L₁) : ℝ) =
      ((tens (stdL E n) L₂).relIndex (tens (stdL E n) L₁) : ℝ) := by
    rw [((TL L₁ hL₁ M Λ hΛ).2.2.2.2.1 L₂ hL₂).1, ((TL L₁ hL₁ M (stdL E n) hΛ₀).2.2.2.2.1 L₂ hL₂).1]
  have hnorm : ‖a * ip V₁ V₂‖ = ‖a * ip v₁ v₂‖ := by
    rw [norm_mul, norm_mul]
    congr 1
    rw [hidx] at ovΛ
    have hk : ((tens (stdL E n) L₂).relIndex (tens (stdL E n) L₁) : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at ov₀
      norm_num at ov₀
    have h2 : ‖ip V₁ V₂‖ ^ 2 = ‖ip v₁ v₂‖ ^ 2 := mul_left_cancel₀ hk (ovΛ.trans ov₀.symm)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

  have hb' : ∀ φ₁ φ₂ : TF n g, IsSB φ₁ → IsSB φ₂ →
      ip (dbl X bas idx φ₁ φ₂) (dbl X bas idx φ₁ φ₂) = (b : ℂ) * (ip φ₁ φ₁ * ip φ₂ φ₂) :=
    fun φ₁ φ₂ h₁ h₂ => (hab φ₁ φ₂ h₁ h₂).2
  obtain ⟨ρ, hρ, hip⟩ := ip_of_support
    (χ := fun x : Matrix (Fin n) (Fin r) E =>
      cexp (π * I * ((Algebra.trace ℚ E (x * β * ccT x).trace : ℚ) : ℂ)))
    (WeylSymmetry v₁ v₂ hv₁.1 hv₂.1).1 (WeylSymmetry V₁ V₂ hV₁.1 hV₂.1).1 (fun x => exp_mul_conj _) hsne htne
    (LAW _ hΛ₀ v₁ v₂ hv₁ hv₂) (LAW Λ hΛ V₁ V₂ hV₁ hV₂)
  have e : (b : ℂ) * (ip v₁ V₁ * conj (ip v₂ V₂)) = a * ip v₁ v₂ * conj (a * ip V₁ V₂) * ρ := by
    rw [← ip_conj hv₂.1 hV₂.1, ← ip_dbl idx hs hn hb' hv₁.1 hv₂.1 hV₁.1 hV₂.1, hip]
  have hph := phase_eq hc₁ hc₂ htne hnorm hb hρ e
  rw [hp₁, hp₂, unitv_smul hV₁.1 hV₁.2.1, unitv_smul hV₂.1 hV₂.2.1, (D9 V₁ V₂ hV₁.1 hV₂.1).2.1,
    Pi.smul_apply, smul_eq_mul, LAW Λ hΛ V₁ V₂ hV₁ hV₂ x]
  split_ifs
  · rw [← hph]
    ring
  · rw [mul_zero]
end GlobalTheory.SW
