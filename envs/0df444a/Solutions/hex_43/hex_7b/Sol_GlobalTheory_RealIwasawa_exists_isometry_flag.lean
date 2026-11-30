-- Prove2me | solution 1 for GlobalTheory.RealIwasawa.exists_isometry_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:49:34.181538+00:00
-- url     : https://prove2.me/submissions/55c5ca54-6c8f-4b55-aeaa-b2a3b8cd1b44

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Theorems.hex_77.hex_52.Thm_GlobalTheory_RealIwasawa_exists_isometry_comp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f7.hex_56.Thm_GlobalTheory_UnitaryExtension_exists_isometry_comp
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
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.RealIwasawa
theorem _root_.solution (W W' : ℕ → Submodule ℂ E) (h0 : W 0 = ⊥) (hW : Monotone W) (hW' : Monotone W')
    (hd : ∀ i, Module.finrank ℂ (W i) = Module.finrank ℂ (W' i)) (l : ℕ) :
    ∃ φ : E →ₗᵢ[ℂ] E, ∀ i ≤ l, ∀ y ∈ W i, φ y ∈ W' i := by
  induction l with
  | zero =>
    refine ⟨LinearIsometry.id, fun i hi y hy => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [h0, Submodule.mem_bot] at hy
    simp [hy]
  | succ l ih =>
    obtain ⟨φ, hφ⟩ := ih
    have e1 := Submodule.finrank_add_inf_finrank_orthogonal (hW (Nat.le_succ l))
    have e2 := Submodule.finrank_add_inf_finrank_orthogonal (hW' (Nat.le_succ l))
    have hD : Module.finrank ℂ ((W l)ᗮ ⊓ W (l + 1) : Submodule ℂ E) =
        Module.finrank ℂ ((W' l)ᗮ ⊓ W' (l + 1) : Submodule ℂ E) := by
      have := hd l
      have := hd (l + 1)
      simp only [Nat.succ_eq_add_one] at e1 e2
      omega
    let ψ := ((stdOrthonormalBasis ℂ ((W l)ᗮ ⊓ W (l + 1) : Submodule ℂ E)).reindex (finCongr hD)).repr.trans
      (stdOrthonormalBasis ℂ ((W' l)ᗮ ⊓ W' (l + 1) : Submodule ℂ E)).repr.symm
    obtain ⟨φ', hφ'⟩ := exists_isometry_comp
      ((W l).subtype.coprod ((W l)ᗮ ⊓ W (l + 1) : Submodule ℂ E).subtype)
      ((φ.toLinearMap.comp (W l).subtype).coprod
        (((W' l)ᗮ ⊓ W' (l + 1) : Submodule ℂ E).subtype.comp ψ.toLinearEquiv.toLinearMap)) (by
      rintro ⟨w, d⟩
      have a1 : inner ℂ (w : E) (d : E) = 0 := (Submodule.mem_orthogonal _ _).1 d.2.1 _ w.2
      have a2 : inner ℂ (φ w) ((ψ d : _) : E) = 0 :=
        (Submodule.mem_orthogonal _ _).1 (ψ d).2.1 _ (hφ l le_rfl _ w.2)
      have b1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ a1
      have b2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ a2
      have c1 : ‖((ψ d : _) : E)‖ = ‖(d : E)‖ := ψ.norm_map d
      rw [c1, φ.norm_map, ← b1] at b2
      exact ((mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 b2).symm)
    have k : ∀ (w : W l) (d : ((W l)ᗮ ⊓ W (l + 1) : Submodule ℂ E)), φ' (w + d) = φ w + ψ d :=
      fun w d => hφ' (w, d)
    refine ⟨φ', fun i hi y hy => ?_⟩
    rcases Nat.lt_or_ge i (l + 1) with hlt | hge
    · have hil : i ≤ l := by omega
      have := k ⟨y, hW hil hy⟩ 0
      simp only [Submodule.coe_zero, add_zero, map_zero] at this
      rw [this]; exact hφ i hil y hy
    · obtain rfl : i = l + 1 := by omega
      rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hW (Nat.le_succ l))] at hy
      obtain ⟨w, hw, d, hd', rfl⟩ := Submodule.mem_sup.1 hy
      have := k ⟨w, hw⟩ ⟨d, hd'⟩
      simp only at this
      rw [this]
      exact add_mem (hW' (Nat.le_succ l) (hφ l le_rfl w hw)) (ψ ⟨d, hd'⟩).2.2
end GlobalTheory.RealIwasawa
