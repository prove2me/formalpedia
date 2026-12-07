-- Prove2me | solution 1 for GlobalTheory.IndLine.Iwasawa.line_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:56:54.959868+00:00
-- url     : https://prove2.me/submissions/6fb812b8-ed8a-406e-aede-8dedd73a953e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Definitions.hex_44.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivatiStatement
import Definitions.hex_61.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLawsStatement
import Definitions.hex_8e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParamSubgroupGeneratorsExistStatement
import Definitions.hex_a7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalarStatement
import Definitions.hex_6e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapStarMul
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDecompositionUnipotent
import Theorems.hex_94.hex_07.Thm_GlobalTheory_IndLine_Iwasawa_incM_piInf
import Theorems.hex_df.hex_f7.Thm_GlobalTheory_IndLine_Iwasawa_exists_parts
import Theorems.hex_0a.hex_67.Thm_GlobalTheory_IndLine_Iwasawa_sumPl_act
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_04.hex_6d.Thm_GlobalTheory_RatAut_exists_parts
import Theorems.hex_f2.hex_6d.Thm_GlobalTheory_RealLift_actsLaws
import Theorems.hex_82.hex_81.Thm_GlobalTheory_RealLift_frameEx_holds
import Theorems.hex_03.hex_9d.Thm_GlobalTheory_RealWeil_exists_parts
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1d.hex_81.Thm_GlobalTheory_T_archHeisenbergDerivatives_exist
import Theorems.hex_ac.hex_9d.Thm_GlobalTheory_T_fockPolynomialSpace_eq_fockImage_of_arch_laws
import Theorems.hex_1f.hex_6f.Thm_GlobalTheory_T_fockToSchrodingerMapExists_of_archHeisenbergDerivatives
import Theorems.hex_00.hex_70.Thm_GlobalTheory_T_lieScalar_of_prints_derEx_vacLine
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_T_oneParamSubgroup_generators_exist
import Theorems.hex_13.hex_9a.Thm_GlobalTheory_T_schwartzFockVacuumLineUnique_of_heisenberg_derivatives
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_8a.hex_36.Thm_GlobalTheory_WeilProduct_exists_parts
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.Iwasawa
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealLift.OneParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s : ℕ}
variable {ι' : Matrix (Fin d₁) (Fin d) E}
namespace GlobalTheory.IndLine.Iwasawa
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ γ ∈ Lines σ W, ∃ γu ∈ Lines σ W, ∃ γl ∈ Lines σ W, ∃ γk ∈ Lines σ W, (∀ t, γu t ∈ unip σ W H') ∧
      (∃ (τ : Multiplicative ℝ →* (AE F E)ˣ) (γ₁ : Multiplicative ℝ →* UA σ W₁.J), γ₁ ∈ Lines σ W₁ ∧
        ∀ t, IsLevi H' (τ t) (γ₁ t) (γl t)) ∧ (∀ t, γk t ∈ KInf σ W B.emb) ∧
      ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ g₁ g₂ g₃ : SInf F (Fin n × Fin d),
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ →
        ActsD (evI F) (fun t => om (1, γu (Multiplicative.ofAdd t))) f g₁ →
        ActsD (evI F) (fun t => om (1, γl (Multiplicative.ofAdd t))) f g₂ →
        ActsD (evI F) (fun t => om (1, γk (Multiplicative.ofAdd t))) f g₃ → f₁ = g₁ + g₂ + g₃ := by
  intro hP F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hpair d₁ W₁ H' i₀ i₁ hH γ hγ
  classical
  have hb := hpair.base
  have hX := hpair.herm
  have hW := hpair.skew
  have hAL : ActsLaws := actsLaws
  have hder : DerEx := GlobalTheory.T.archHeisenbergDerivatives_exist
  have hvl : VacLine := GlobalTheory.T.schwartzFockVacuumLineUnique_of_heisenberg_derivatives hder
  choose A hA hAθ using fun w => frameEx_holds _ _ _ _ _ (hX.sig w) (hX.cartan w)
  choose C hC hCθ using fun w => frameEx_holds _ _ _ _ _ (hW.sig w) (hW.cartan w)
  have hA1 : ∀ w, IsFrame ((1 : ℂ) • (incM F X.J).map (piInf (B.emb w))) (A w) := fun w => by
    rw [incM_piInf, one_smul]; exact hA w
  have hC1 : ∀ w, IsFrame (Complex.I • (incM F W.J).map (piInf (B.emb w))) (C w) := fun w => by
    rw [incM_piInf]; exact hC w
  have fr : Framed B.emb (incM F X.J) (incM F W.J) 1 Complex.I A C := ⟨one_mul _, hA1, hC1⟩
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.T.fockToSchrodingerMapExists_of_archHeisenbergDerivatives hder F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ M.co 1 Complex.I A C hb.cm hb.std fr
  have hr := GlobalTheory.T.fockPolynomialSpace_eq_fockImage_of_arch_laws hAL hder hvl F E σ _ _ _ _ _ _ X W M B.ψ B.emb A C Φ hb.cm hb.std fr hAθ hCθ hΦ
  have hwp : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F X.J) (incM F W.J) M.co χX χW om := hpair.weil
  obtain ⟨c, hact⟩ := GlobalTheory.T.lieScalar_of_prints_derEx_vacLine hP hder hvl F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ M.co 1 Complex.I A C Φ _ hb.cm hb.std fr hΦ
    hwp.1.1
  obtain ⟨Y, hY, hgen⟩ := GlobalTheory.T.oneParamSubgroup_generators_exist F E σ (Fin d) r' s' B.emb (incM F W.J) Complex.I C hb.cm hC1 γ hγ
  obtain ⟨γu, hu, γl, hl, γk, hk, h1, h2, h3, Yu, Yl, Yk, gu, gl, gk, hsum⟩ := exists_parts hb.cm hW hH hC Y hY
  refine ⟨γu, hu, γl, hl, γk, hk, h1, h2, h3, fun f hf f₁ g₁ g₂ g₃ a0 a1 a2 a3 => ?_⟩
  rw [← hr] at hf
  obtain ⟨T, rfl⟩ := hf
  have val : ∀ δ ∈ Lines σ W, ∀ Z, IsGen B.emb C δ Z → ∀ g : SInf F (Fin n × Fin d),
      ActsD (evI F) (fun t => om (1, δ (Multiplicative.ofAdd t))) (Φ T) g →
      g = Φ (sumPl (fun w => fockAct2 r s r' s' (Z w) + (c w * (Z w).trace) • 1) T) := fun δ hδ Z hZ g hg =>
    (hAL F (Fin n × Fin d) _ _ _).2.2.1 _ hg
      ((hAL F (Fin n × Fin d) _ _ (Φ T)).1 _ (fun t => map_zero _) (hact δ hδ Z hZ T))
  rw [val γ hγ Y hgen f₁ a0, val γu hu Yu gu g₁ a1, val γl hl Yl gl g₂ a2, val γk hk Yk gk g₃ a3, sumPl_act _ c hsum,
    LinearMap.add_apply, LinearMap.add_apply, Φ.map_add, Φ.map_add]
end GlobalTheory.IndLine.Iwasawa
