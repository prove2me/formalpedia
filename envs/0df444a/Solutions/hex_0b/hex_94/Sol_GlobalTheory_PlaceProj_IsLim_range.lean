-- Prove2me | solution 1 for GlobalTheory.PlaceProj.IsLim.range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:18.849278+00:00
-- url     : https://prove2.me/submissions/bce5ffc3-1eec-41b1-b589-53b226da603b

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Theorems.hex_37.hex_12.Thm_GlobalTheory_PlaceProj_mm_neg
import Theorems.hex_d6.hex_54.Thm_GlobalTheory_PlaceProj_exists_ge_vec
import Theorems.hex_41.hex_c4.Thm_GlobalTheory_PlaceProj_mulVec_ge
import Theorems.hex_82.hex_fd.Thm_GlobalTheory_PlaceProj_twisted_der_eq_zero
import Theorems.hex_7c.hex_0e.Thm_GlobalTheory_PlaceProj_exists_not_mem_forall_mem
import Theorems.hex_a6.hex_d4.Thm_GlobalTheory_PlaceProj_frob_iter
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_PlaceProj_eq_em_of_not_mm
import Theorems.hex_c2.hex_40.Thm_GlobalTheory_PlaceProj_IsLim_eig
import Theorems.hex_59.hex_6e.Thm_GlobalTheory_PlaceProj_IsLim_comm
import Theorems.hex_7e.hex_f4.Thm_GlobalTheory_PlaceProj_IsLim_idem
import Theorems.hex_09.hex_b6.Thm_GlobalTheory_PlaceProj_seq_zero
import Theorems.hex_22.hex_ce.Thm_GlobalTheory_PlaceProj_exists_hom_of_eig
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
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
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n : Type} [Fintype n] [DecidableEq n]
variable {ρ : O →+* Matrix n n C} {a : ℕ → O} {M : Matrix n n C}
namespace GlobalTheory.PlaceProj
namespace IsLim
theorem _root_.solution [IsAlgClosed C] {d : ℕ} [NeZero d] (h : IsLim V ρ a M) (hρ : ∀ x i j, V.Ge 0 (ρ x i j))
    (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x))
    (hfr : ∀ a x, V.MM (em (a + 1) x - em a x ^ V.l))
    (hsep : ∀ a a', a ≠ a' → ∃ x, V.v (em a x - em a' x) = 0) (ε : O) (hε : ∃ y, ε * ε - ε = (V.l : O) * y)
    (hε1 : ∀ a, V.MM (em a ε - 1)) (hεP : ∀ x : O, (∀ a, V.MM (em a x)) → ∃ y, ε * x = (V.l : O) * y)
    (ha : ∀ m, ∃ y, a m * a m - a m = (V.l : O) ^ m * y) (ha0 : ∀ m, ∃ y, a m - ε = (V.l : O) * y)
    (U : Submodule C (n → C)) (hU : ∀ t v, (∀ x, ρ x *ᵥ v = em t x • v) → v ∈ U) (v : n → C) : M *ᵥ v ∈ U := by
  let f : O → Module.End C (n → C) := fun x => (ρ x).mulVecLin
  have hf : ∀ x v, f x v = ρ x *ᵥ v := fun _ _ => rfl
  have hcomm : ∀ x y, Commute (f x) (f y) := fun x y => LinearMap.ext fun v => by
    simp only [Module.End.mul_apply, hf]
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, mul_comm]
  have hM : ∀ x, Commute (f x) M.mulVecLin := fun x => LinearMap.ext fun v => (h.comm hρ x v).symm
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
    (fun x y _ => hcomm x y) (fun x => Module.End.iSup_maxGenEigenspace_eq_top (f x))
  suffices hle : (⊤ : Submodule C (n → C)) ≤ U.comap M.mulVecLin from hle Submodule.mem_top
  rw [← htop]
  refine iSup_le fun χ u hu => ?_
  let W : Submodule C (n → C) := (⨅ x, (f x).maxGenEigenspace (χ x)) ⊓ LinearMap.eqLocus M.mulVecLin LinearMap.id
  have hMu : M *ᵥ u ∈ W := by
    refine ⟨?_, h.idem hρ ha u⟩
    rw [SetLike.mem_coe, Submodule.mem_iInf] at *
    exact fun x => Module.End.mapsTo_maxGenEigenspace_of_comm (hM x) (χ x) (hu x)
  show M *ᵥ u ∈ U
  let N : O → Module.End C (n → C) := fun x => f x - χ x • 1
  have hN : ∀ x v, N x v = ρ x *ᵥ v - χ x • v := fun _ _ => rfl
  have hNc : ∀ x y, Commute (N x) (N y) := fun x y =>
    ((hcomm x y).sub_right ((Commute.one_right _).smul_right _)).sub_left ((Commute.one_left _).smul_left _)
  have hNW : ∀ x, ∀ v ∈ W, N x v ∈ W := by
    intro x v hv
    refine W.sub_mem ⟨?_, ?_⟩ (W.smul_mem _ hv)
    · have h1 := hv.1
      rw [SetLike.mem_coe, Submodule.mem_iInf] at *
      exact fun y => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm y x) (χ y) (h1 y)
    · have h2 : M *ᵥ v = v := hv.2
      show M *ᵥ (ρ x *ᵥ v) = ρ x *ᵥ v
      rw [h.comm hρ, h2]
  have hNn : ∀ x, ∀ v ∈ W, ∃ k : ℕ, (N x ^ k) v = 0 := by
    intro x v hv
    have h1 := hv.1
    rw [SetLike.mem_coe, Submodule.mem_iInf] at h1
    exact (Module.End.mem_maxGenEigenspace _ _ _).1 (h1 x)
  by_cases hW : W ≤ ⊥
  · have : M *ᵥ u = 0 := hW hMu
    rw [this]; exact U.zero_mem
  obtain ⟨w, hwW, hw0, hw⟩ := exists_not_mem_forall_mem N hNc W ⊥ hNW hNn hW
  have hw' : ∀ x, ρ x *ᵥ w = χ x • w := fun x => sub_eq_zero.1 (hw x)
  obtain ⟨ψ, hψχ, hψ⟩ := exists_hom_of_eig hρ χ w hw0 hw'
  have hχ : χ = ψ := funext fun x => (hψχ x).symm
  have hmm : ¬ V.MM (ψ ε) := by
    intro hm
    have h1 := h.eig ψ 0 (seq_zero ha ha0 ψ hψ hm) w (fun x => by rw [hw', hψχ])
    have h2 : M *ᵥ w = w := hwW.2
    rw [h2, zero_smul] at h1
    exact hw0 h1
  obtain ⟨t, ht⟩ := eq_em_of_not_mm em hint hfr hsep ε hε hε1 hεP ψ hψ hmm
  have hχt : ∀ x, χ x = em t x := fun x => by rw [← hψχ, ht]
  let K : Submodule C (n → C) := ⨅ x, LinearMap.ker (N x)
  have hK : ∀ v, v ∈ K ↔ ∀ x, ρ x *ᵥ v = em t x • v := fun v => by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, hN, sub_eq_zero, hχt]
  have hWK : W ≤ K := by
    by_contra hWK
    obtain ⟨z, -, hz0, hz⟩ := exists_not_mem_forall_mem N hNc W K hNW hNn hWK
    apply hz0
    rw [hK]
    intro x
    funext i
    obtain ⟨w, hw⟩ := exists_ge_vec (V := V) z
    let D : O →+ C := AddMonoidHom.mk' (fun x => (ρ x *ᵥ z) i - em t x * z i) (fun x y => by
      simp only [map_add, add_mulVec, Pi.add_apply]; ring)
    have hD : ∀ x, D x = (ρ x *ᵥ z) i - em t x * z i := fun _ => rfl
    refine sub_eq_zero.1 (twisted_der_eq_zero (em t) (em t) (hint t) (hint t) (fun x => by simpa using mm_zero) ε hε
      (hε1 t) d (NeZero.ne d) (fun x => hεP _ fun s => ?_) D (fun x y => ?_) w
      (fun x => (mulVec_ge (hρ x) hw i).sub ((hint t x).mul_int (hw i))) x)
    · simpa using mm_neg (frob_iter em hint hfr s x d)
    · have h1 := congrFun ((hK _).1 (hz y) x) i
      rw [hN, hχt, mulVec_sub, mulVec_smul, mulVec_mulVec, ← map_mul] at h1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      simp only [hD, map_mul (em t)]
      linear_combination h1
  exact hU t _ ((hK _).1 (hWK hMu))
end IsLim
end GlobalTheory.PlaceProj
