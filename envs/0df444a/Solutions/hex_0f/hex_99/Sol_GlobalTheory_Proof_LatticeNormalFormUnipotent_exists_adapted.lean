-- Prove2me | solution 1 for GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:38:15.578806+00:00
-- url     : https://prove2.me/submissions/063f77dd-e815-4d06-a5ac-efef9f241ec1

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
import Theorems.hex_1d.hex_87.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_exists_smul_mem
import Theorems.hex_b5.hex_3e.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_exists_eq_span_zpow
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {O F Y : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y] {c : ℕ}
namespace GlobalTheory.Proof.LatticeNormalFormUnipotent
theorem _root_.solution {q : O} (hq : Irreducible q) {X : Submodule F Y} {a : Fin c → Y}
    (p : Y →ₗ[F] X) (φ : Fin c → Y →ₗ[F] F) (ha : ∀ i j, φ i (a j) = if j = i then 1 else 0)
    (hy : ∀ y, y = p y + ∑ i, φ i y • a i) (Λ : Submodule O Y) [hΛ : Submodule.IsLattice F Λ] :
    ∃ (e : Fin c → ℤ) (u : Fin c → Y), (∀ i, φ i (u i) = 1) ∧ (∀ i j, i < j → φ j (u i) = 0) ∧
      Λ = Λ ⊓ X.restrictScalars O ⊔ ⨆ i, Submodule.span O {(algebraMap O F q) ^ (e i) • u i} := by
  have hq0 : algebraMap O F q ≠ 0 := by
    simpa using hq.ne_zero
  let W : Fin c → Submodule O Y := fun i => ⨅ j, ⨅ (_ : i < j), LinearMap.ker ((φ j).restrictScalars O)
  have hW : ∀ i y, y ∈ W i ↔ ∀ j, i < j → φ j y = 0 := fun i y => by simp [W]
  have hI : ∀ i, ∃ e : ℤ, (Λ ⊓ W i).map ((φ i).restrictScalars O) =
      Submodule.span O {(algebraMap O F q) ^ e} := by
    intro i
    refine exists_eq_span_zpow hq _ (Submodule.FG.map _ (hΛ.fg.of_le inf_le_left)) ?_
    obtain ⟨s, hs, hsa⟩ := exists_smul_mem (F := F) Λ (a i)
    rw [Submodule.ne_bot_iff]
    refine ⟨_, ⟨s • a i, ⟨hsa, (hW _ _).2 fun j hj => ?_⟩, rfl⟩, ?_⟩
    · simp [ha, hj.ne]
    · simpa [ha, Algebra.smul_def] using hs
  choose e he using hI
  have hv : ∀ i, ∃ v ∈ Λ, (∀ j, i < j → φ j v = 0) ∧ φ i v = (algebraMap O F q) ^ (e i) := by
    intro i
    have : (algebraMap O F q) ^ (e i) ∈ (Λ ⊓ W i).map ((φ i).restrictScalars O) := by
      rw [he]; exact Submodule.mem_span_singleton_self _
    obtain ⟨v, ⟨h1, h2⟩, h3⟩ := this
    exact ⟨v, h1, (hW _ _).1 h2, h3⟩
  choose v hvΛ hv0 hv1 using hv
  have hz : ∀ i, (algebraMap O F q) ^ (e i) ≠ 0 := fun i => zpow_ne_zero _ hq0
  refine ⟨e, fun i => ((algebraMap O F q) ^ (e i))⁻¹ • v i, fun i => ?_, fun i j hij => ?_, ?_⟩
  · rw [map_smul, hv1, smul_eq_mul, inv_mul_cancel₀ (hz i)]
  · rw [map_smul, hv0 i j hij, smul_zero]
  simp only [fun i => smul_inv_smul₀ (hz i) (v i)]
  refine le_antisymm ?_ (sup_le inf_le_left (iSup_le fun i => ?_))
  swap
  · rw [Submodule.span_singleton_le_iff_mem]; exact hvΛ i
  have key : ∀ k : ℕ, ∀ y ∈ Λ, (∀ j : Fin c, k ≤ j.1 → φ j y = 0) →
      y ∈ Λ ⊓ X.restrictScalars O ⊔ ⨆ i, Submodule.span O {v i} := by
    intro k
    induction k with
    | zero =>
      intro y hyΛ h
      refine Submodule.mem_sup_left ⟨hyΛ, ?_⟩
      have h1 := hy y
      simp only [fun j => h j (Nat.zero_le _), zero_smul, Finset.sum_const_zero, add_zero] at h1
      show y ∈ X
      rw [h1]
      exact (p y).2
    | succ k ih =>
      intro y hyΛ h
      by_cases hk : k < c
      · have : φ ⟨k, hk⟩ y ∈ (Λ ⊓ W ⟨k, hk⟩).map ((φ ⟨k, hk⟩).restrictScalars O) :=
          ⟨y, ⟨hyΛ, (hW _ _).2 fun j hj => h j hj⟩, rfl⟩
        rw [he, Submodule.mem_span_singleton] at this
        obtain ⟨o, ho⟩ := this
        have h2 := ih (y - o • v ⟨k, hk⟩) (sub_mem hyΛ (Λ.smul_mem _ (hvΛ _))) (fun j hj => by
          rcases hj.eq_or_lt with hj | hj
          · obtain rfl : j = ⟨k, hk⟩ := Fin.ext hj.symm
            rw [map_sub, LinearMap.map_smul_of_tower, hv1, ho, sub_self]
          · rw [map_sub, LinearMap.map_smul_of_tower, h j hj, hv0 ⟨k, hk⟩ j hj, smul_zero, sub_self])
        rw [← sub_add_cancel y (o • v ⟨k, hk⟩)]
        exact add_mem h2 (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨k, hk⟩
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
      · exact ih y hyΛ (fun j hj => by have := j.2; omega)
  exact fun y hyΛ => key c y hyΛ (fun j hj => by have := j.2; omega)
end GlobalTheory.Proof.LatticeNormalFormUnipotent
