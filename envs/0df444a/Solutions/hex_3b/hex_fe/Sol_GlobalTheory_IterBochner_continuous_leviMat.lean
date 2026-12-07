-- Prove2me | solution 1 for GlobalTheory.IterBochner.continuous_leviMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:15.155227+00:00
-- url     : https://prove2.me/submissions/99f6895a-620f-4ab9-a86a-d3af6fb1d96c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Theorems.hex_b4.hex_e9.Thm_GlobalTheory_IterBochner_isTopologicalRing_AE
import Theorems.hex_02.hex_ce.Thm_P2M_GlobalTheory_IterBochner_continuous_cA__e9f6a022af96
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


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
open GlobalTheory GlobalTheory.IterBochner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.IterBochner
theorem _root_.solution {n₁ : ℕ} {J₁ : Matrix (Fin n₁) (Fin n₁) E} (H : Plane E (n₁ + 2) n₁) (s t : Fin (n₁ + 2) → E)
    (u : Fin (n₁ + 2) → Fin n₁ → E) {X : Type} [TopologicalSpace X] (a : X → (AE F E)ˣ) (b : X → UA σ J₁)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p : X => leviMat σ H s t u (a p) (b p) := by
  haveI := isTopologicalRing_AE (F := F) (E := E)
  have h1 : Continuous fun p : X => (a p : AE F E) := Units.continuous_val.comp ha
  have h2 : Continuous fun p : X => cA σ (((a p)⁻¹ : (AE F E)ˣ) : AE F E) :=
    continuous_cA'.comp (Units.continuous_coe_inv.comp ha)
  have h3 : Continuous fun p : X => mat (b p) :=
    Units.continuous_val.comp (continuous_subtype_val.comp hb)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hv : Continuous fun p : X =>
      inclR (F := F) (AF F) (s j) • ((a p : AE F E) • incV F H.x) + (incM F H.ι * mat (b p)) *ᵥ incV F (u j) +
        inclR (F := F) (AF F) (t j) • (cA σ (((a p)⁻¹ : (AE F E)ˣ) : AE F E) • incV F H.y) :=
by
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact (continuous_const : Continuous fun _ : X => inclR (F := F) (AF F) (s j)).smul
        (h1.smul (continuous_const : Continuous fun _ : X => incV F H.x))
    · exact ((continuous_const : Continuous fun _ : X => incM F H.ι).matrix_mul h3).matrix_mulVec
        (continuous_const : Continuous fun _ : X => incV F (u j))
    · exact (continuous_const : Continuous fun _ : X => inclR (F := F) (AF F) (t j)).smul
        (h2.smul (continuous_const : Continuous fun _ : X => incV F H.y))
  exact (continuous_apply i).comp hv
end GlobalTheory.IterBochner
