-- Prove2me | solution 1 for GlobalTheory.IsoPhaseNonzero.exists_phase_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:02.952245+00:00
-- url     : https://prove2.me/submissions/07e8238a-9eb3-4391-b10e-c6281cdc1ac4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_e7.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharExistsNeOne
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseNontrivialCharacter
import Theorems.hex_7a.hex_2a.Thm_GlobalTheory_IsoPhaseNonzero_eq_zero_of_vecMul_gram
import Theorems.hex_e5.hex_fc.Thm_GlobalTheory_IsoPhaseNonzero_hA_single
import Theorems.hex_50.hex_17.Thm_GlobalTheory_IsoPhaseNonzero_phase_elt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_be.hex_78.Thm_GlobalTheory_AdelicU_cm_conj_conj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_OddRank_col
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ee.hex_6d.Thm_GlobalTheory_SplitCentral_cA_cA
import Theorems.hex_47.hex_e5.Thm_GlobalTheory_StdPsiNontrivial_exists_ne_one_of_isStd
import Theorems.hex_fc.hex_79.Thm_GlobalTheory_UnipMass_Unitary_cA_inclR
import Theorems.hex_83.hex_eb.Thm_GlobalTheory_UnipMass_hA_incM_incV
import Theorems.hex_89.hex_7a.Thm_GlobalTheory_UnipMass_hA_incV
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_finrank_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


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
open GlobalTheory GlobalTheory.IsoPhaseNonzero
open GlobalTheory.UnipMass
namespace GlobalTheory.IsoPhaseNonzero
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r' s' : ℕ), B.IsGood σ → W.IsSkew σ B r' s' →
    H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ w : Fin d₁ → E, w ≠ 0 → ∃ g ∈ unip σ W H', B.ψ (GlobalTheory.IsoPhase.phase σ W H' w g) ≠ 1 := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' i₀ i₁ r' s' hB hW hH' w hw
  have hσ : ∀ a, σ (σ a) = a := cm_conj_conj hB.cm
  have horthA : ∀ z, hA σ W.J (incM F H'.ι *ᵥ z) (incV F H'.x) = 0 := by
    intro z
    rw [hA_incM_incV]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 := (hH'.orth (Pi.single j 1)).1
    rw [Matrix.mulVec_single_one] at h1
    rw [show (fun i => H'.ι i j) = H'.ι.col j from rfl, h1, map_zero, mul_zero]
  have h : Hyp σ W H' := ⟨hσ, hW.skew, by rw [hA_incV, hH'.xx, map_zero], horthA⟩
  obtain ⟨j, hj⟩ : ∃ j, (w ᵥ* W₁.J) j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hw (eq_zero_of_vecMul_gram hσ hW hH' w (funext hcon))
  obtain ⟨s₀, hs₀⟩ := GlobalTheory.StdPsiNontrivial.exists_ne_one_of_isStd F B.ψ hB.std
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : Nontrivial (AF F) := (AdeleRing.algebraMap_injective (𝓞 F) F).nontrivial
  haveI : StrongRankCondition (AF F) := commRing_strongRankCondition _
  set e := (w ᵥ* W₁.J) j with he
  set t : AF F := algebraMap F (AF F) ((Module.finrank F E : F)⁻¹) * s₀ with ht
  set β : AE F E := cA σ (inclR (F := F) (AF F) e⁻¹ * algebraMap (AF F) (AE F E) t) with hβ
  set b : Fin d₁ → AE F E := Pi.single j β with hb
  set half : AE F E := inclR (F := F) (AF F) (2⁻¹ : E) with hhalf_def
  have hhalf : (2 : AE F E) * half = 1 := by
    rw [hhalf_def, ← map_ofNat (inclR (F := F) (AF F)) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have hσhalf : cA σ half = half := by rw [hhalf_def, cA_inclR, map_inv₀, map_ofNat]
  set X := hA σ W.J (incM F H'.ι *ᵥ b) (incM F H'.ι *ᵥ b) with hX
  have hcX : cA σ X = -X := hA_skew hσ hW.skew _ _
  have hc : -(half * X) - cA σ (-(half * X)) = -X := by
    rw [map_neg, map_mul, hσhalf, hcX]
    linear_combination (-X) * hhalf
  refine ⟨((elt h b (-(half * X)) hc : unip σ W H') : UA σ W.J), (elt h b _ hc).2, ?_⟩
  rw [phase_elt h hH'.xy (fun u => (hH'.orth u).2), hH'.gram, hb, hA_single, hβ, cA_cA hσ, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hj, map_one, one_mul, Algebra.trace_algebraMap, Module.finrank_baseChange]
  have hn : (Module.finrank F E : F) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [nsmul_eq_mul, ht, ← mul_assoc, show (Module.finrank F E : AF F) = algebraMap F (AF F) (Module.finrank F E) from
    (map_natCast _ _).symm, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]
  exact hs₀
end GlobalTheory.IsoPhaseNonzero
