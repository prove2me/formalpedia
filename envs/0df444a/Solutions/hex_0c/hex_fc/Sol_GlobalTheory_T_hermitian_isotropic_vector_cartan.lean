-- Prove2me | solution 1 for GlobalTheory.T.hermitian_isotropic_vector_cartan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:02:40.749994+00:00
-- url     : https://prove2.me/submissions/6a22e1fd-4931-483f-88fe-dd50e3adc572

import Mathlib
import Definitions.hex_9f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianIsotropicVectorCartan
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_2f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPlaceComponentAdeleConjugationEqComplexConj
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxAdaptedPlaneEvaluation
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicColumnsRingIsoComplex
import Definitions.hex_20.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfCom
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_28.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianIsotropicVectorCartanStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4f.hex_3e.Thm_GlobalTheory_IwArchLocal_iwasawa_arch_isotropic_line
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (M θ g g' : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ), Mᴴ = M → IsCartan M θ → g * g' = 1 → gᵀ * M * g.map star = M → x ≠ 0 → x ⬝ᵥ M *ᵥ star x = 0 → ∃ k k' : Matrix (Fin n) (Fin n) ℂ, k * k' = 1 ∧ kᵀ * M * k.map star = M ∧ Commute k θ ∧ ∃ β : ℂ, β ≠ 0 ∧ (g * k') *ᵥ x = β • x := by
  first | exact @GlobalTheory.IwArchLocal.iwasawa_arch_isotropic_line | exact GlobalTheory.IwArchLocal.iwasawa_arch_isotropic_line | (intros; apply GlobalTheory.IwArchLocal.iwasawa_arch_isotropic_line <;> assumption)
end _root_.GlobalTheory.T
