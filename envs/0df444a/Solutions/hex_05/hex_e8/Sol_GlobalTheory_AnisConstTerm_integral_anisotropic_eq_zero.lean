-- Prove2me | solution 1 for GlobalTheory.AnisConstTerm.integral_anisotropic_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T13:45:21.946904+00:00
-- url     : https://prove2.me/submissions/91f6e103-7c46-4a83-a6a5-7e0e02cf5970

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_05.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralUnipotentTranslateStatement
import Definitions.hex_8a.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapPairCompatStatement
import Definitions.hex_be.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapPairCompatAltBis
import Definitions.hex_8c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharExistsNeOneStatement
import Definitions.hex_04.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionUnitary
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_CoinvIrr_std
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_59.Thm_GlobalTheory_T_eval_map_pair_compat
import Theorems.hex_b4.hex_09.Thm_GlobalTheory_T_eval_map_pair_compat_alt
import Theorems.hex_ed.hex_9b.Thm_GlobalTheory_T_exists_central_unipotent_translate
import Theorems.hex_88.hex_16.Thm_GlobalTheory_T_standard_adelic_char_exists_ne_one
import Theorems.hex_ef.hex_ef.Thm_P2M_GlobalTheory_UnipMass_countable_ratU__f22125970962
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.AnisConstTerm
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.AnisConstTerm
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (M : Model σ X W) (M₁ : Model σ X W₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ),
    H'.IsAdapted σ B W W₁ i₀ i₁ → M₁.IsGood B.ψ → ∀ (e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁), IsEv B M M₁ 1 H'.ι (iso0 n H') e₀ → ∀ (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ (μ : Measure (unip σ W H')) (𝓕 : Set (unip σ W H')), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ Ψ ∈ schA F (Fin n × Fin d), ∀ ξ : Fin n → E, form σ X.J ξ ξ ≠ 0 →
      ∫ u in 𝓕, thetaSum F (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F ξ) (incV F H'.y)) (om (1, u.1) Ψ))) ∂μ = 0 := by
  intro hKP F E _ _ _ _ _ σ B n d d₁ X W W₁ M M₁ H' i₀ i₁ hH hM₁ e₀ he₀ χX χW om r s r' s' hP μ 𝓕 hμ h𝓕 h1 Ψ hΨ ξ hξ
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  haveI : IsTopologicalGroup (UA σ W.J) := inferInstance
  haveI : BorelSpace (UA σ W.J) := ⟨rfl⟩
  obtain ⟨κ, hκ, hph⟩ := GlobalTheory.T.eval_map_pair_compat hKP F E σ B n d d₁ X W W₁ M M₁ H' i₀ i₁ hH hM₁ e₀ he₀ χX χW om r s r' s' hP ξ hξ
  obtain ⟨s₀, hs₀⟩ := GlobalTheory.T.standard_adelic_char_exists_ne_one F B.ψ hP.base.std
  let k : (AF F)ˣ := Units.map (algebraMap F (AF F) : F →* AF F) (Units.mk0 κ hκ)
  have ht : (s₀ * ((k⁻¹ : (AF F)ˣ) : AF F)) * algebraMap F (AF F) κ = s₀ := by
    rw [mul_assoc, show algebraMap F (AF F) κ = (k : AF F) from rfl, Units.inv_mul, mul_one]
  obtain ⟨z, hzU, hzc, hzy⟩ := GlobalTheory.T.exists_central_unipotent_translate F E σ B d d₁ W W₁ H' i₀ i₁ r' s' hP.base.cm hP.skew hH (s₀ * ((k⁻¹ : (AF F)ˣ) : AF F))
  set T : UA σ W.J → ℂ := fun u => thetaSum F (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F ξ) (incV F H'.y)) (om (1, u) Ψ))) with hTdef
  have hT : ∀ u, T (z * u) = B.ψ s₀ * T u := fun u => by
    have := hph _ z hzU hzy u Ψ hΨ
    rw [ht] at this
    exact this
  have hR : ∀ γ ∈ ratU σ W.J, γ ∈ unip σ W H' → ∀ u, T (γ * u) = T u := fun γ hγ hγU u =>
    GlobalTheory.T.eval_map_pair_compat_alt hKP F E σ B n d d₁ X W W₁ M M₁ H' i₀ i₁ hH hM₁ e₀ he₀ χX χW om r s r' s' hP ξ γ hγ hγU u Ψ hΨ

  set z' : unip σ W H' := ⟨z, hzU⟩
  haveI : Countable ((ratU σ W.J).subgroupOf (unip σ W H')) := GlobalTheory.UnipMass.countable_ratU' σ W.J (unip σ W H')
  letI : MeasurableSpace ((ratU σ W.J).subgroupOf (unip σ W H')) := ⊤
  haveI : MeasurableSMul ((ratU σ W.J).subgroupOf (unip σ W H')) (unip σ W H') :=
    { measurable_const_smul := fun c => measurable_const_mul (c : unip σ W H')
      measurable_smul_const := fun _ => measurable_from_top }
  haveI : SMulInvariantMeasure ((ratU σ W.J).subgroupOf (unip σ W H')) (unip σ W H') μ :=
    ⟨fun c _ _ => measure_preimage_mul μ (c : unip σ W H') _⟩
  let f : unip σ W H' ≃ᵐ unip σ W H' := MeasurableEquiv.mulLeft z'
  have hpres : MeasurePreserving f μ μ := measurePreserving_mul_left μ z'
  have h𝓕' : IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) (f ⁻¹' 𝓕) μ := by
    refine h𝓕.preimage_of_equiv hpres.quasiMeasurePreserving (e := id) Function.bijective_id ?_
    intro g x
    apply Subtype.ext
    show z * ((g : unip σ W H') * x : unip σ W H').1 = ((g : unip σ W H') : UA σ W.J) * (z * x.1)
    rw [Subgroup.coe_mul, ← mul_assoc, hzc _ (g : unip σ W H').2, mul_assoc]
  have hinvz : ∀ (g : (ratU σ W.J).subgroupOf (unip σ W H')) (x : unip σ W H'), T (z * (g • x).1) = T (z * x.1) := by
    intro g x
    show T (z * ((g : unip σ W H') * x : unip σ W H').1) = _
    rw [Subgroup.coe_mul, ← mul_assoc, hzc _ (g : unip σ W H').2, mul_assoc]
    exact hR _ (Subgroup.mem_subgroupOf.1 g.2) (g : unip σ W H').2 _
  have A : ∫ u in 𝓕, T (z * u.1) ∂μ = ∫ u in f ⁻¹' 𝓕, T (z * u.1) ∂μ := h𝓕.setIntegral_eq h𝓕' hinvz
  have B' : ∫ u in f ⁻¹' 𝓕, T (z * u.1) ∂μ = ∫ u in 𝓕, T u.1 ∂μ :=
    hpres.setIntegral_preimage_emb f.measurableEmbedding (fun u : unip σ W H' => T u.1) 𝓕
  have C : ∫ u in 𝓕, T (z * u.1) ∂μ = B.ψ s₀ * ∫ u in 𝓕, T u.1 ∂μ := by
    simp_rw [hT]; exact integral_const_mul _ _
  have D : (B.ψ s₀ - 1) * ∫ u in 𝓕, T u.1 ∂μ = 0 := by
    rw [sub_mul, ← C, A, B', one_mul, sub_self]
  exact (mul_eq_zero.1 D).resolve_left (sub_ne_zero.2 hs₀)
end GlobalTheory.AnisConstTerm
