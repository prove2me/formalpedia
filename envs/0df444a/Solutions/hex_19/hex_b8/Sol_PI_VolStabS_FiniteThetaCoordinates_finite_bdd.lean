-- Prove2me | solution 1 for PI.VolStabS.FiniteThetaCoordinates.finite_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:39:21.577313+00:00
-- url     : https://prove2.me/submissions/1d6a0448-0198-4dc7-8e1d-6f59b3cb2c31

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_37.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FinTheta
import Theorems.hex_a5.hex_eb.Thm_PI_VolStabS_FiniteThetaCoordinates_norm_emb_le_one_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open PI PI.VolStabS PI.VolStabS.FiniteThetaCoordinates
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
namespace PI.VolStabS.FiniteThetaCoordinates
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 F))) (C : HeightOneSpectrum (𝓞 F) → ℝ)
    (Ci : InfinitePlace F → ℝ) :
    {x : F | (∀ v, ‖FinitePlace.embedding v x‖ ≤ C v) ∧
      (∀ v ∉ S, ‖FinitePlace.embedding v x‖ ≤ 1) ∧ ∀ w : InfinitePlace F, w x ≤ Ci w}.Finite := by
  classical
  set N : ℕ := ∏ v ∈ S, Ideal.absNorm v.asIdeal with hN
  have hNint : ∀ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (N : F)‖ ≤ 1 := by
    intro v
    have := FinitePlace.norm_le_one F v (N : 𝓞 F)
    simpa using this
  have hNlt : ∀ v ∈ S, ‖FinitePlace.embedding v (N : F)‖ < 1 := by
    intro v hv
    have hmem : (N : 𝓞 F) ∈ v.asIdeal := by
      rw [hN, ← Finset.mul_prod_erase S (fun v => Ideal.absNorm v.asIdeal) hv, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem v.asIdeal)
    have := (FinitePlace.norm_lt_one_iff_mem F v (N : 𝓞 F)).2 hmem
    simpa using this
  have hN0 : (N : F) ≠ 0 := by
    rw [Nat.cast_ne_zero, hN, Finset.prod_ne_zero_iff]
    intro v _
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have hk : ∀ v ∈ S, ∃ k : ℕ, ‖FinitePlace.embedding v (N : F)‖ ^ k * max (C v) 1 ≤ 1 := by
    intro v hv
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 (lt_of_lt_of_le zero_lt_one
      (le_max_right (C v) 1))) (hNlt v hv)
    exact ⟨k, ((lt_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_right (C v) 1))).1 hk).le⟩
  choose! kv hkv using hk
  set K := S.sup kv
  set D : F := (N : F) ^ K
  have hD0 : D ≠ 0 := pow_ne_zero _ hN0
  set Bi : ℝ := ∑ w : InfinitePlace F, w D * max (Ci w) 0
  refine ((Embeddings.finite_of_norm_le F ℂ Bi).preimage
    (mul_right_injective₀ hD0).injOn).subset ?_
  rintro x ⟨hC, hS, hI⟩
  refine ⟨?_, fun φ => ?_⟩
  · have hle : ∀ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (D * x)‖ ≤ 1 := by
      intro v
      rw [map_mul, map_pow, norm_mul, norm_pow]
      by_cases hv : v ∈ S
      · calc ‖FinitePlace.embedding v (N : F)‖ ^ K * ‖FinitePlace.embedding v x‖
            ≤ ‖FinitePlace.embedding v (N : F)‖ ^ kv v * max (C v) 1 :=
              mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) (hNint v) (Finset.le_sup hv))
                ((hC v).trans (le_max_left _ _)) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
          _ ≤ 1 := hkv v hv
      · exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hNint v)) (norm_nonneg _) (hS v hv)
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (D * x)
      (fun v => (norm_emb_le_one_iff v _).1 (hle v))
    show IsIntegral ℤ (D * x)
    rw [← hy]
    exact RingOfIntegers.isIntegral_coe y
  · rw [map_mul, norm_mul, ← InfinitePlace.apply, ← InfinitePlace.apply]
    calc InfinitePlace.mk φ D * InfinitePlace.mk φ x
        ≤ InfinitePlace.mk φ D * max (Ci (InfinitePlace.mk φ)) 0 :=
          mul_le_mul_of_nonneg_left ((hI _).trans (le_max_left _ _)) (apply_nonneg _ _)
      _ ≤ Bi := Finset.single_le_sum (f := fun w : InfinitePlace F => w D * max (Ci w) 0)
          (fun w _ => mul_nonneg (apply_nonneg _ _) (le_max_right _ _)) (Finset.mem_univ _)
end PI.VolStabS.FiniteThetaCoordinates
