-- Prove2me | solution 1 for PI.SRW.assembly_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:54:36.196047+00:00
-- url     : https://prove2.me/submissions/3f6bc8fb-2f5a-4c30-a1aa-87a0f9f12d78

import Mathlib
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Theorems.hex_fc.hex_31.Thm_PI_SRW_first_dual_reduction
import Theorems.hex_21.hex_3e.Thm_PI_SRW_second_dual_reduction
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW
namespace PI.SRW
theorem _root_.solution : AsmStep := by
  intro E _ _ _ S r T aa F0 Λ hC f hF hiso
  have hE := first_dual_reduction E S r T aa F0 Λ hC
  have hFd := second_dual_reduction E S r T aa F0 Λ hC f hF
  obtain ⟨_, _, hz, _, hX, _, _, _⟩ := hC
  have herm : ∀ x y, star (S.hT x y) = S.hT y x := fun x y => by
    rw [← starRingEnd_apply]
    exact LinearMap.isSymm_def.1 S.herm x y
  have hfe : ∀ c a, S.hT (f c) (F0.e a) = if a = c then 1 else 0 := fun c a => by
    rw [← herm, hF.1 a c]
    by_cases h : a = c <;> simp [h]
  have hXle : Formalism.L2.SG.Saturated.latSpan aa F0.e ≤ Λ := by
    intro x hx
    have h2 : x ∈ XLam Λ (⟨F0, F0.z⟩ : LFlag S r T) := hX ▸ hx
    exact (Submodule.mem_inf.1 h2).1
  have hYle : Formalism.L2.SG.Saturated.latSpan (fun a => (aa a)⁻¹) f ≤ Λ := by
    rw [Formalism.L2.SG.Saturated.latSpan, Submodule.span_le]
    rintro _ ⟨a, y, hy, rfl⟩
    exact hFd a y hy
  let L : Submodule (𝓞 E) S.V :=
    Λ ⊓ ⨅ a, (LinearMap.ker ((S.hT (F0.e a)).restrictScalars (𝓞 E)) ⊓
      LinearMap.ker ((S.hT (f a)).restrictScalars (𝓞 E)))
  have hmemL : ∀ x, x ∈ L ↔ x ∈ Λ ∧ ∀ a, S.hT (F0.e a) x = 0 ∧ S.hT (f a) x = 0 := fun x => by
    simp [L, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨f, L, hiso, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [hF.1 a b]
  · intro x hx a
    exact ((hmemL x).1 hx).2 a
  · exact (hmemL _).2 ⟨hz, fun a => ⟨F0.z_orth a, hF.2.1 a⟩⟩
  · apply le_antisymm
    · intro l hl
      have hPmem : (∑ a, S.hT (f a) l • F0.e a) ∈ Formalism.L2.SG.Saturated.latSpan aa F0.e :=
        Submodule.sum_mem _ (fun a _ => Submodule.subset_span ⟨a, _, hF.2.2 a l hl, rfl⟩)
      have hQmem : (∑ b, S.hT (F0.e b) l • f b) ∈ Formalism.L2.SG.Saturated.latSpan (fun a => (aa a)⁻¹) f :=
        Submodule.sum_mem _ (fun b _ => Submodule.subset_span ⟨b, _, hE b l hl, rfl⟩)
      have hμ : l - (∑ a, S.hT (f a) l • F0.e a) - (∑ b, S.hT (F0.e b) l • f b) ∈ L := by
        rw [hmemL]
        refine ⟨Λ.sub_mem (Λ.sub_mem hl (hXle hPmem)) (hYle hQmem), fun c => ⟨?_, ?_⟩⟩
        · simp [map_sum, F0.e_iso, hF.1, Finset.sum_ite_eq]
        · simp [map_sum, hfe, hiso, Finset.sum_ite_eq']
      have hsplit : l = (∑ a, S.hT (f a) l • F0.e a) +
          (l - (∑ a, S.hT (f a) l • F0.e a) - (∑ b, S.hT (F0.e b) l • f b)) +
          (∑ b, S.hT (F0.e b) l • f b) := by abel
      rw [hsplit]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup hPmem hμ) hQmem
    · exact sup_le (sup_le hXle (fun x hx => ((hmemL x).1 hx).1)) hYle
end PI.SRW
