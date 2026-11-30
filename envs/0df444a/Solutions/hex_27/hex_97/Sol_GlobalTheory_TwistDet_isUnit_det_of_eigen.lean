-- Prove2me | solution 1 for GlobalTheory.TwistDet.isUnit_det_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:49:36.683375+00:00
-- url     : https://prove2.me/submissions/0b14a1fa-26e7-4a88-ba47-adf66e612794

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bb.hex_1f.Thm_GlobalTheory_exists_common_eigenvector_mem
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
open Formalism.MainNotions.IntegralHeckeForms Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
open IsLocalRing
namespace GlobalTheory.TwistDet
theorem _root_.solution {O : Type} [CommRing O] [IsLocalRing O] [IsAlgClosed (ResidueField O)] {W : Type}
    [AddCommGroup W] [Module O W] {n : ℕ} {bs : Fin n → W} (hbs : LinearIndependent O bs) {κ : Type}
    (good : ℕ → κ → Prop) (T : ℕ → κ → Module.End O W) (t : ℕ → κ → Matrix (Fin n) (Fin n) O)
    (hT : ∀ k p k' p', good k p → good k' p' → T k p * T k' p' = T k' p' * T k p)
    (ht : ∀ k p, good k p → ∀ a, T k p (bs a) = ∑ c, t k p c a • bs c) (s : Finset ℕ) (p₀ : κ) (c : ℕ → O)
    (hs : ∀ k ∈ s, good k p₀)
    (h : ∀ x ∈ Submodule.span O (Set.range bs), x ∉ maximalIdeal O • Submodule.span O (Set.range bs) →
      ∀ ev : ℕ → κ → O, (∀ k p, good k p → T k p x - ev k p • x ∈ maximalIdeal O • Submodule.span O (Set.range bs)) →
      IsUnit (1 + ∑ k ∈ s, c k * ev k p₀)) :
    IsUnit (1 + ∑ k ∈ s, c k • t k p₀).det := by
  classical
  let φ : (Fin n → O) →ₗ[O] W := Fintype.linearCombination O bs
  have hφ : Function.Injective φ := hbs.fintypeLinearCombination_injective
  have hφr : LinearMap.range φ = Submodule.span O (Set.range bs) := Fintype.range_linearCombination O bs
  have hφT : ∀ k p, good k p → ∀ v, T k p (φ v) = φ ((t k p).mulVec v) := by
    intro k p hg v
    simp only [φ, Fintype.linearCombination_apply, map_sum, map_smul, ht k p hg, Matrix.mulVec, dotProduct,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have hmem : ∀ v, φ v ∈ maximalIdeal O • Submodule.span O (Set.range bs) ↔ ∀ a, v a ∈ maximalIdeal O := by
    intro v
    rw [← hφr, ← Submodule.map_top, ← Submodule.map_smul'']
    constructor
    · rintro ⟨v', hv', e⟩
      obtain rfl := hφ e
      refine Submodule.smul_induction_on hv' (fun r hr y _ a => Ideal.mul_mem_right _ _ hr)
        fun y z hy hz a => Ideal.add_mem _ (hy a) (hz a)
    · intro hv
      refine ⟨v, ?_, rfl⟩
      rw [pi_eq_sum_univ v]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem_smul (hv a) trivial
  have hcomm : ∀ k p k' p', good k p → good k' p' → t k p * t k' p' = t k' p' * t k p := by
    intro k p k' p' hg hg'
    refine Matrix.ext_of_mulVec_single fun a => hφ ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hφT _ _ hg, ← hφT _ _ hg', ← hφT _ _ hg', ← hφT _ _ hg]
    exact LinearMap.congr_fun (hT k p k' p' hg hg') _
  by_contra hne
  let ρ := residue O
  let Pm : Matrix (Fin n) (Fin n) (ResidueField O) := 1 + ∑ k ∈ s, ρ (c k) • (t k p₀).map ρ
  have hPm : Pm.det = 0 := by
    have : ρ (1 + ∑ k ∈ s, c k • t k p₀).det = Pm.det := by
      rw [RingHom.map_det]
      congr 1
      ext a b
      simp [Pm, Matrix.one_apply, Matrix.sum_apply, apply_ite]
    rw [← this]
    exact (residue_eq_zero_iff _).2 hne
  let T' : {kp : ℕ × κ // good kp.1 kp.2} → (Fin n → ResidueField O) →ₗ[ResidueField O] (Fin n → ResidueField O) :=
    fun kp => Matrix.toLin' ((t kp.1.1 kp.1.2).map ρ)
  have hc' : ∀ k p k' p', good k p → good k' p' →
      (t k p).map ρ * (t k' p').map ρ = (t k' p').map ρ * (t k p).map ρ := by
    intro k p k' p' hg hg'
    rw [← Matrix.map_mul, ← Matrix.map_mul, hcomm k p k' p' hg hg']
  obtain ⟨v, hv, hv0, hev⟩ := GlobalTheory.exists_common_eigenvector_mem T'
    (fun i j v => by simp only [T', Matrix.toLin'_apply, Matrix.mulVec_mulVec, hc' _ _ _ _ i.2 j.2])
    (LinearMap.ker (Matrix.toLin' Pm))
    (by
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hPm
      exact (Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩)
    (by
      intro i v hv
      have : Pm * (t i.1.1 i.1.2).map ρ = (t i.1.1 i.1.2).map ρ * Pm := by
        simp only [Pm, add_mul, mul_add, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
          mul_smul_comm]
        congr 1
        exact Finset.sum_congr rfl fun k hk => by rw [hc' _ _ _ _ (hs k hk) i.2]
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
      simp only [T', Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec, this, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])
  choose lam hlam using hev
  choose lift hlift using residue_surjective (R := O)
  let x : Fin n → O := fun a => lift (v a)
  have hx : ρ ∘ x = v := funext fun a => hlift _
  let ev : ℕ → κ → O := fun k p => if hg : good k p then lift (lam ⟨(k, p), hg⟩) else 0
  have hev : ∀ k p, good k p → ((t k p).map ρ).mulVec v = ρ (ev k p) • v := by
    intro k p hg
    have := hlam ⟨(k, p), hg⟩
    simp only [ev, dif_pos hg, ρ, hlift]
    exact this
  have hu := h (φ x) (hφr ▸ LinearMap.mem_range_self φ x)
    (by
      rw [hmem]
      intro h0
      exact hv0 (hx ▸ funext fun a => (residue_eq_zero_iff _).2 (h0 a))) ev
    (by
      intro k p hg
      rw [hφT k p hg, ← map_smul, ← map_sub, hmem]
      intro a
      rw [← residue_eq_zero_iff]
      have := congrFun (hev k p hg) a
      rw [← hx, ← RingHom.map_mulVec] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, sub_eq_zero]
      exact this)
  have h2 : Pm.mulVec v = ρ (1 + ∑ k ∈ s, c k * ev k p₀) • v := by
    simp only [Pm, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, map_add, map_one,
      map_sum, map_mul, add_smul, one_smul, Finset.sum_smul, mul_smul]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [hev k p₀ (hs k hk)]
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, h2, smul_eq_zero] at hv
  exact hv.elim (hu.map ρ).ne_zero hv0
end GlobalTheory.TwistDet
