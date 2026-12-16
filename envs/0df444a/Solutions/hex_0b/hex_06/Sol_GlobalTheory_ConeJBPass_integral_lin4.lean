-- Prove2me | solution 1 for GlobalTheory.ConeJBPass.integral_lin4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:42:35.987721+00:00
-- url     : https://prove2.me/submissions/d451b46c-cf99-4d77-86db-e24a632ad665

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_42.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfolding
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCompact
import Definitions.hex_85.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBHaarMeasureIntegralStatement
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBHaarMeasureUnfoldingStatement
import Definitions.hex_bc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarThird
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_a8.hex_58.Thm_GlobalTheory_JetConj_JetRel_sub
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_ce.hex_dc.Thm_GlobalTheory_ProdThetaConj_ConjPair_const_mul
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_8b.hex_46.Thm_GlobalTheory_ThetaAlgebraic_Good_const_mul
import Theorems.hex_d2.hex_28.Thm_GlobalTheory_ThetaFunctionalUnique_const_mul
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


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
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeJBPass
namespace GlobalTheory.ConeJBPass
theorem _root_.solution {α V : Type} [MeasurableSpace α] {ρ : Measure α} (L : V → α → ℂ) (hL : ∀ v, Integrable (L v) ρ)
    (x₁ x₂ x₃ x₄ : V) (A A' : ℂ) :
    (∫ q, L x₁ q ∂ρ) - A' * (∫ q, L x₂ q ∂ρ) - A * (∫ q, L x₃ q ∂ρ) + A * A' * (∫ q, L x₄ q ∂ρ) =
      ∫ q, (L x₁ q - A' * L x₂ q - A * L x₃ q + A * A' * L x₄ q) ∂ρ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (show Integrable (fun q => L x₁ q) ρ from hL x₁) (show Integrable (fun q => A' * L x₂ q) ρ from (hL x₂).const_mul A'),
    ← integral_sub (show Integrable (fun q => L x₁ q - A' * L x₂ q) ρ from (hL x₁).sub ((hL x₂).const_mul A'))
      (show Integrable (fun q => A * L x₃ q) ρ from (hL x₃).const_mul A),
    ← integral_add (show Integrable (fun q => L x₁ q - A' * L x₂ q - A * L x₃ q) ρ from ((hL x₁).sub ((hL x₂).const_mul A')).sub ((hL x₃).const_mul A))
      (show Integrable (fun q => A * A' * L x₄ q) ρ from (hL x₄).const_mul (A * A'))]
end GlobalTheory.ConeJBPass
