-- Prove2me | solution 1 for PositivityTheory.ThKW.LagrangianIntegralFactorisation.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:12:18.54707+00:00
-- url     : https://prove2.me/submissions/ff962bfa-226d-4267-a686-eb2e4343bcdb

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Periodic
import Definitions.hex_b8.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_InvHerm
import Definitions.hex_94.hex_52.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LeviGLInvVal
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_OneAddPow
import Definitions.hex_24.hex_ee.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MfacInvMul
import Definitions.hex_c5.hex_74.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DiagonalLagrangianIntegralSiegelParabolicTransfo
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_Cont_HolValueAt_div
import Theorems.hex_96.hex_21.Thm_GlobalTheory_Cont_IsExtAt_div
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b4.hex_fa.Thm_GlobalTheory_SplitFlip_CondLE_div
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_04.hex_f8.Thm_PositivityTheory_ThKW_PhaseFourierInjectivity_change
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LagrangianIntegralFactorisation
open PositivityTheory.ThKW.ModulusFactorDefinition
namespace PositivityTheory.ThKW.LagrangianIntegralFactorisation
theorem _root_.solution {V G T : Type} [AddCommGroup V] [Module ℂ V] [Group G] [TopologicalSpace G] [Group T]
    [TopologicalSpace T]
    (Th : V → Prop) (hadd : ∀ (a b : ℂ) f g, Th f → Th g → Th (a • f + b • g))
    (ω : G →* Module.End ℂ V) (hpres : ∀ h f, Th f → Th (ω h f))
    (L : V → ℂ) (hL : ∀ (a b : ℂ) f g, Th f → Th g → L (a • f + b • g) = a * L f + b * L g)
    (rel : G → T → Prop) (hrel_mul : ∀ a b s u, rel a s → rel b u → rel (a * b) (s * u))
    (hrel_inv : ∀ a s, rel a s → rel a⁻¹ s⁻¹)
    (mf : T → ℝ) (hmf1 : mf 1 = 1) (hmfpos : ∀ t, 0 < mf t) (hmfmul : ∀ s t, mf (s * t) = mf s * mf t)
    (hnorm : ∀ h t, rel h t → ∀ f, Th f → ‖L (ω h f)‖ = mf t * ‖L f‖)
    (m : T →* G) (hmc : Continuous m) (hm : ∀ t, rel (m t) t)
    (hcont : ∀ f, Th f → Continuous fun h => L (ω h f))
    (Q : Set G) (hrat : ∀ γ ∈ Q, ∀ t, rel γ t → ∀ f, Th f → L (ω γ f) = L f)
    (hconj : ∀ k : ℕ, 0 < k → ∃ M s, rel M s ∧ ∀ n, rel n 1 → M * n * M⁻¹ = n ^ (k * k)) :
    ∃ α : T →* Circle, Continuous α ∧ (∀ t, m t ∈ Q → α t = 1) ∧
      ∀ h t, rel h t → ∀ f, Th f → L (ω h f) = (α t : ℂ) * (mf t : ℂ) * L f := by
  by_cases h0 : ∀ g, Th g → L g = 0
  · refine ⟨1, continuous_const, fun _ _ => rfl, fun h t _ f hf => ?_⟩
    rw [h0 _ (hpres h f hf), h0 f hf, mul_zero]
  push Not at h0
  obtain ⟨f₀, hf₀, hne⟩ := h0
  obtain ⟨K, hKdef⟩ : ∃ K : G → ℂ, K = fun h => L (ω h f₀) / L f₀ := ⟨_, rfl⟩
  have hKap : ∀ h, K h = L (ω h f₀) / L f₀ := fun h => by rw [hKdef]

  have hlaw : ∀ h t, rel h t → ∀ f, Th f → L (ω h f) = K h * L f := by
    intro h t hr f hf
    have hg := hadd (L f₀) (-L f) f f₀ hf hf₀
    have hLg : L (L f₀ • f + (-L f) • f₀) = 0 := by rw [hL _ _ _ _ hf hf₀]; ring
    have hωg : L (ω h (L f₀ • f + (-L f) • f₀)) = 0 := by
      have := hnorm h t hr _ hg
      rw [hLg, norm_zero, mul_zero] at this
      exact norm_eq_zero.1 this
    rw [map_add, map_smul, map_smul, hL _ _ _ _ (hpres h f hf) (hpres h f₀ hf₀)] at hωg
    rw [hKap, div_mul_eq_mul_div, eq_div_iff hne]
    linear_combination hωg
  have hnK : ∀ h t, rel h t → ‖K h‖ = mf t := by
    intro h t hr
    rw [hKap, norm_div, hnorm h t hr f₀ hf₀, mul_div_assoc, div_self (norm_ne_zero_iff.2 hne), mul_one]
  have hKmul : ∀ h₁ h₂ t₁, rel h₁ t₁ → K (h₁ * h₂) = K h₁ * K h₂ := by
    intro h₁ h₂ t₁ hr
    rw [hKap (h₁ * h₂), map_mul, Module.End.mul_apply, hlaw h₁ t₁ hr _ (hpres h₂ f₀ hf₀), hKap h₂]
    ring
  have hK1 : K 1 = 1 := by rw [hKap, map_one, Module.End.one_apply, div_self hne]
  have hKpow : ∀ n, rel n 1 → ∀ j : ℕ, K (n ^ j) = K n ^ j := by
    intro n hn j
    induction j with
    | zero => rw [pow_zero, pow_zero, hK1]
    | succ j ih => rw [pow_succ', hKmul n _ 1 hn, ih, pow_succ']
  have hKconj : ∀ M s, rel M s → ∀ n, rel n 1 → K (M * n * M⁻¹) = K n := by
    intro M s hM n hn
    rw [mul_assoc, hKmul M _ s hM, hKmul n _ 1 hn]
    have hMM : K M * K M⁻¹ = 1 := by rw [← hKmul M M⁻¹ s hM, mul_inv_cancel, hK1]
    linear_combination K n * hMM
  have hunip : ∀ n, rel n 1 → K n = 1 := by
    intro n hn
    obtain ⟨M₂, s₂, hM₂, hc₂⟩ := hconj 2 (by norm_num)
    obtain ⟨M₃, s₃, hM₃, hc₃⟩ := hconj 3 (by norm_num)
    have e4 : K n ^ 4 = K n := by
      have := hKconj M₂ s₂ hM₂ n hn
      rwa [hc₂ n hn, hKpow n hn] at this
    have e9 : K n ^ 9 = K n := by
      have := hKconj M₃ s₃ hM₃ n hn
      rwa [hc₃ n hn, hKpow n hn] at this
    have hn0 : K n ≠ 0 := by
      intro h
      have := hnK n 1 hn
      rw [h, norm_zero, hmf1] at this
      exact zero_ne_one this
    have e3 : K n ^ 3 = 1 := by
      have h3 : K n * (K n ^ 3 - 1) = 0 := by linear_combination e4
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hn0)
    rw [← e9, show (9 : ℕ) = 3 * 3 from rfl, pow_mul, e3, one_pow]
  have hKm : ∀ t, ‖K (m t)‖ = mf t := fun t => hnK _ t (hm t)
  have hmf0 : ∀ t, ((mf t : ℝ) : ℂ) ≠ 0 := fun t => Complex.ofReal_ne_zero.2 (hmfpos t).ne'
  have hαn : ∀ t, K (m t) / ((mf t : ℝ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    intro t
    rw [mem_sphere_zero_iff_norm, norm_div, hKm, Complex.norm_real, Real.norm_of_nonneg (hmfpos t).le,
      div_self (hmfpos t).ne']
  let αf : T → Circle := fun t => ⟨K (m t) / ((mf t : ℝ) : ℂ), hαn t⟩
  have hαf : ∀ t, ((αf t : Circle) : ℂ) = K (m t) / ((mf t : ℝ) : ℂ) := fun t => rfl
  let α : T →* Circle :=
    { toFun := αf
      map_one' := by
        apply Circle.coe_inj.1
        rw [hαf, Circle.coe_one, map_one, hK1, hmf1, Complex.ofReal_one, div_one]
      map_mul' := fun s t => by
        apply Circle.coe_inj.1
        rw [Circle.coe_mul, hαf, hαf, hαf, map_mul, hKmul _ _ s (hm s), hmfmul, Complex.ofReal_mul,
          div_mul_div_comm] }
  have hαa : ∀ t, ((α t : Circle) : ℂ) = K (m t) / ((mf t : ℝ) : ℂ) := fun t => rfl
  refine ⟨α, ?_, ?_, ?_⟩
  · refine continuous_induced_rng.2 ?_
    change Continuous fun t => ((α t : Circle) : ℂ)
    have e : (fun t => ((α t : Circle) : ℂ)) = fun t => K (m t) / ((‖K (m t)‖ : ℝ) : ℂ) := by
      funext t; rw [hαa, hKm]
    rw [e]
    have hKc : Continuous fun t => K (m t) := by
      have : (fun t => K (m t)) = fun t => L (ω (m t) f₀) / L f₀ := funext fun t => hKap _
      rw [this]
      exact ((hcont f₀ hf₀).comp hmc).div_const _
    exact hKc.div (Complex.continuous_ofReal.comp (continuous_norm.comp hKc))
      fun t => by rw [hKm]; exact hmf0 t
  · intro t ht
    have hK : K (m t) = 1 := by
      rw [hKap, hrat _ ht t (hm t) f₀ hf₀, div_self hne]
    have hmt : mf t = 1 := by rw [← hKm, hK, norm_one]
    apply Circle.coe_inj.1
    rw [hαa, hK, hmt, Complex.ofReal_one, div_one, Circle.coe_one]
  · intro h t hr f hf
    have hr1 : rel ((m t)⁻¹ * h) 1 := by
      have := hrel_mul _ _ _ _ (hrel_inv _ _ (hm t)) hr
      rwa [inv_mul_cancel] at this
    have hKh : K h = K (m t) := by
      have := hKmul (m t) ((m t)⁻¹ * h) t (hm t)
      rwa [mul_inv_cancel_left, hunip _ hr1, mul_one] at this
    rw [hlaw h t hr f hf, hKh, hαa, div_mul_cancel₀ _ (hmf0 t)]
end PositivityTheory.ThKW.LagrangianIntegralFactorisation
