-- Prove2me | solution 1 for GlobalTheory.ThK.ConeEuler.StabComp.comp_mem_of_isStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:13.598667+00:00
-- url     : https://prove2.me/submissions/a1b06401-7321-4765-af26-139b2c4b80b1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Theorems.hex_1a.hex_30.Thm_GlobalTheory_ThK_ConeEuler_StabComp_map_piInf_of_one
import Theorems.hex_f3.hex_2c.Thm_GlobalTheory_ThK_ConeEuler_StabComp_map_piInf_of_zero
import Theorems.hex_33.hex_4c.Thm_GlobalTheory_ThK_ConeEuler_StabComp_idem_mulVec_mem
import Theorems.hex_04.hex_63.Thm_GlobalTheory_ThK_ConeEuler_StabComp_evFin_eFin_mem
import Theorems.hex_1d.hex_b3.Thm_GlobalTheory_ThK_ConeEuler_StabComp_evFin_eInf_mem
import Theorems.hex_66.hex_96.Thm_GlobalTheory_ThK_ConeEuler_StabComp_evInf_eInf
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_55.hex_b2.Thm_GlobalTheory_ThK_ConeEuler_mat_compArch
import Theorems.hex_82.hex_34.Thm_GlobalTheory_ThK_ConeEuler_mat_compAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler GlobalTheory.ThK.ConeEuler.StabComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.ConeEuler.StabComp
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (X : Spc F E n) (K : Subgroup (UA σ X.J)) (hK : IsStab B K) :
    ∀ k ∈ K, (∀ v : Pl F, compAt σ X.J v k ∈ K) ∧ compArch σ X.J k ∈ K := by
  intro k hk
  obtain ⟨h1, h2⟩ := (hK k).1 hk
  refine ⟨fun v => (hK _).2 ⟨fun w => ?_, fun z hz => ?_⟩, (hK _).2 ⟨fun w => ?_, fun z hz => ?_⟩⟩
  · rw [mat_compAt, map_piInf_of_zero _ rfl]
    exact Commute.one_left _
  · rw [← map_inv, mat_compAt, mat_compAt]
    exact ⟨idem_mulVec_mem (evFin_eFin_mem v) hz (h2 z hz).1, idem_mulVec_mem (evFin_eFin_mem v) hz (h2 z hz).2⟩
  · rw [mat_compArch, map_piInf_of_one _ (evInf_eInf w)]
    exact h1 w
  · rw [← map_inv, mat_compArch, mat_compArch]
    exact ⟨idem_mulVec_mem evFin_eInf_mem hz (h2 z hz).1, idem_mulVec_mem evFin_eInf_mem hz (h2 z hz).2⟩
end GlobalTheory.ThK.ConeEuler.StabComp
