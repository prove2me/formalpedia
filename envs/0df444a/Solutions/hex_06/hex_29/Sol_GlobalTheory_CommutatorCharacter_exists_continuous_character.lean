-- Prove2me | solution 1 for GlobalTheory.CommutatorCharacter.exists_continuous_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:29:45.845825+00:00
-- url     : https://prove2.me/submissions/6dca0d90-4469-4552-bc0b-42936892c5b2

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_64.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousCharacter
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_CommutatorCharacter_kap_add_nsmul
import Theorems.hex_ca.hex_a7.Thm_GlobalTheory_CommutatorCharacter_vecHom_apply
import Theorems.hex_67.hex_9b.Thm_GlobalTheory_CommutatorCharacter_continuous_toZModPow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.CommutatorCharacter
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.CommutatorCharacter
theorem _root_.solution :
    ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (N N' : ℕ)
      (Λ : AddSubgroup (VC D N N')), Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt (tor0 D cc δ) Λ →
      ∀ (n r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (x : VC D N N'),
      (∀ i, vecOf D cc δ (b i) ∈ Λ) → p ^ n • x ∈ Λ →
      ∃ ψ : C(Fin r → ℤ_[p], ℂ_[p]),
        (∀ a : Fin r → ℤ_[p], ψ a =
          lamC lam (kap D (tor0 D cc δ) (Formalism.L2.Ker.I3.JetMomA.vecZ D (tor0 D cc δ) δ p n b a) x)) ∧
        ∀ a : Fin r → ℤ, ψ (fun i => (a i : ℤ_[p])) =
          lamC lam (kap D (tor0 D cc δ) (vecOf D cc δ (∑ i, (a i : D.host.E) • b i)) x) := by
  intro D cc δ p _ lam N N' Λ hI n r b x hb hx
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let F : (Fin r → ZMod (p ^ n)) → ℂ_[p] := fun c =>
    lamC lam (kap D (tor0 D cc δ) (vecOf D cc δ (∑ i, (((c i).val : ℕ) : D.host.E) • b i)) x)
  have hc : Continuous fun a : Fin r → ℤ_[p] => F fun i => PadicInt.toZModPow n (a i) := by
    letI : TopologicalSpace (ZMod (p ^ n)) := ⊥
    haveI : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
    exact (continuous_of_discreteTopology (f := F)).comp
      (continuous_pi fun i => (continuous_toZModPow n id).comp (continuous_apply i))
  refine ⟨⟨_, hc⟩, fun a => rfl, fun a => ?_⟩
  show F _ = _
  have hw : vecOf D cc δ (∑ i, (a i / (p ^ n : ℕ)) • b i) ∈ Λ := by
    rw [← vecHom_apply, map_sum]
    exact sum_mem fun i _ => by rw [map_zsmul]; exact zsmul_mem (hb i) _
  have hs : ∑ i, (a i : D.host.E) • b i =
      ∑ i, (((PadicInt.toZModPow n (a i : ℤ_[p])).val : ℕ) : D.host.E) • b i +
        p ^ n • ∑ i, (a i / (p ^ n : ℕ)) • b i := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_intCast, ← Int.cast_natCast, ZMod.val_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
      ← natCast_zsmul, smul_smul, ← add_smul, Int.emod_add_mul_ediv]
  simp only [F]
  rw [hs, ← vecHom_apply cc δ (_ + _), map_add, map_nsmul, vecHom_apply, vecHom_apply,
    kap_add_nsmul _ hI _ _ hw hx]
end GlobalTheory.CommutatorCharacter
