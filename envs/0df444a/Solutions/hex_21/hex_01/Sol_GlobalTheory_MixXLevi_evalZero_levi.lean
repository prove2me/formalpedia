-- Prove2me | solution 1 for GlobalTheory.MixXLevi.evalZero_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:23:06.134732+00:00
-- url     : https://prove2.me/submissions/842c0c08-e2f1-4654-b587-342fcefeea38

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d9.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneRestrictionStatement
import Definitions.hex_3e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneThetaIntegralStatement
import Definitions.hex_c4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneLocalFactorStatement
import Definitions.hex_04.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairSeesawIdentity
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_c2.hex_46.Thm_GlobalTheory_T_hermitian_adapted_plane_local_factor
import Theorems.hex_3f.hex_d3.Thm_GlobalTheory_T_hermitian_adapted_plane_restriction
import Theorems.hex_9b.hex_d4.Thm_GlobalTheory_T_hermitian_adapted_plane_theta_integral
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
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
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.MixXLevi
namespace GlobalTheory.MixXLevi
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (n₁ : ℕ) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ : ℕ) (M₁ : Model σ X₁ W) (om₁ : Rep σ X₁ W) (r₁ s₁ : ℕ),
      H.IsAdapted σ B X X₁ j₀ j₁ → IsPair B M₁ χX χW om₁ r₁ s₁ r' s' →
      ∀ e, IsEv B M M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e →
      ∀ (t : (AE F E)ˣ) (g₁ : UA σ X₁.J) (m : UA σ X.J), IsLevi H t g₁ m → ∀ Φ ∈ schA F (Fin n × Fin d),
        e (om (m, 1) Φ) = ((χW t : ℂ) * (((absE F E t : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) • om₁ (g₁, 1) (e Φ) := by
  intro hPr F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP n₁ X₁ H j₀ j₁ M₁ om₁ r₁ s₁ hH hP₁ e he t g₁ m hm Φ hΦ
  obtain ⟨mt, hmt⟩ := GlobalTheory.T.hermitian_adapted_plane_restriction hPr F E σ B n d X W M χX χW om r s r' s' hP n₁ X₁ H j₀ j₁ M₁ om₁ r₁ s₁ hH hP₁ t
  have hinv : mat mt⁻¹ * mat mt = 1 := by
    show ((mt⁻¹ : UA σ X.J).1.1) * mt.1.1 = 1
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  have hmul : mat (mt⁻¹ * m) = mat mt⁻¹ * mat m := rfl
  have hone : mat (1 : UA σ X₁.J) = 1 := rfl
  have hcA : cA σ t.1 * cA σ (t⁻¹ : (AE F E)ˣ).1 = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  obtain ⟨hx, hy, hι⟩ := hm
  obtain ⟨hx', hy', hι'⟩ := hmt
  have key : IsLevi H 1 g₁ (mt⁻¹ * m) := by
    have ex : mat mt⁻¹ *ᵥ incV F H.x = (t⁻¹ : (AE F E)ˣ).1 • incV F H.x := by
      have h1 : t.1 • (mat mt⁻¹ *ᵥ incV F H.x) = incV F H.x := by
        rw [← Matrix.mulVec_smul, ← hx', Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      calc mat mt⁻¹ *ᵥ incV F H.x = (t⁻¹ : (AE F E)ˣ).1 • (t.1 • (mat mt⁻¹ *ᵥ incV F H.x)) := by
            rw [smul_smul, Units.inv_mul, one_smul]
        _ = _ := by rw [h1]
    have ey : mat mt⁻¹ *ᵥ incV F H.y = cA σ t.1 • incV F H.y := by
      have h1 : cA σ (t⁻¹ : (AE F E)ˣ).1 • (mat mt⁻¹ *ᵥ incV F H.y) = incV F H.y := by
        rw [← Matrix.mulVec_smul, ← hy', Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      calc mat mt⁻¹ *ᵥ incV F H.y = cA σ t.1 • (cA σ (t⁻¹ : (AE F E)ˣ).1 • (mat mt⁻¹ *ᵥ incV F H.y)) := by
            rw [smul_smul, hcA, one_smul]
        _ = _ := by rw [h1]
    have eι : mat mt⁻¹ * incM F H.ι = incM F H.ι := by
      have h1 : mat mt * incM F H.ι = incM F H.ι := by rw [hι', hone, Matrix.mul_one]
      calc mat mt⁻¹ * incM F H.ι = mat mt⁻¹ * (mat mt * incM F H.ι) := by rw [h1]
        _ = _ := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul, ex, smul_smul, Units.mul_inv, Units.val_one]
    · rw [hmul, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, ey, smul_smul, mul_comm, hcA, inv_one, Units.val_one,
        map_one]
    · rw [hmul, Matrix.mul_assoc, hι, ← Matrix.mul_assoc, eι]
  have hsp := (IsUWeilPair.isUSplitting hP.weil).pres
  have hpair : ((m, 1) : UA σ X.J × UA σ W.J) = (mt, 1) * (mt⁻¹ * m, 1) :=
    Prod.ext (mul_inv_cancel_left mt m).symm (mul_one 1).symm
  rw [hpair, map_mul, Module.End.mul_apply]
  rw [GlobalTheory.T.hermitian_adapted_plane_theta_integral hPr F E σ B n d X W M χX χW om r s r' s' hP n₁ X₁ H j₀ j₁ M₁ om₁ r₁ s₁ hH hP₁ e he t mt ⟨hx', hy', hι'⟩ _ (hsp _ _ hΦ)]
  rw [GlobalTheory.T.hermitian_adapted_plane_local_factor hPr F E σ B n d X W M χX χW om r s r' s' hP n₁ X₁ H j₀ j₁ M₁ om₁ r₁ s₁ hH hP₁ e he g₁ _ key Φ hΦ]
end GlobalTheory.MixXLevi
