-- Prove2me | solution 1 for GlobalTheory.LoopV.Cov.covolume_congruence_stabiliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:08:49.006885+00:00
-- url     : https://prove2.me/submissions/2e543b55-7b65-4276-9079-5c9fbd05e8ba

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_28.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizerStatement
import Definitions.hex_6e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRootStatement
import Definitions.hex_1b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBoundStatement
import Definitions.hex_86.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroupStatement
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
import Theorems.hex_bf.hex_de.Thm_GlobalTheory_LoopV_Cov_fund_sub
import Theorems.hex_8c.hex_0f.Thm_GlobalTheory_LoopV_Cov_expT_map
import Theorems.hex_a3.hex_94.Thm_GlobalTheory_LoopV_Cov_expT_conj
import Theorems.hex_94.hex_20.Thm_GlobalTheory_LoopV_Cov_det_upUni
import Theorems.hex_b3.hex_aa.Thm_GlobalTheory_LoopV_Cov_det_loUni
import Theorems.hex_51.hex_17.Thm_GlobalTheory_LoopV_Cov_lieU_sub
import Theorems.hex_c9.hex_92.Thm_GlobalTheory_LoopV_Cov_roots_trans
import Theorems.hex_22.hex_55.Thm_GlobalTheory_LoopV_Cov_exists_lattice
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LoopV_Cov_ofRoots_sub_one
import Theorems.hex_68.hex_e9.Thm_GlobalTheory_LoopV_Cov_discrete_lattice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_LieCovol_det_upUni
import Theorems.hex_f2.hex_22.Thm_GlobalTheory_LoopV_Cell_ptMat_det
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans
import Theorems.hex_14.hex_10.Thm_GlobalTheory_LoopV_Cover_countable_of_discrete
import Theorems.hex_02.hex_b8.Thm_GlobalTheory_T_exists_covering_set_exp_lie_lattice_rootGroup
import Theorems.hex_c5.hex_b5.Thm_GlobalTheory_T_exponential_unipotent_stabilizer
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_T_gramUnipotentLieLattice_domain_volume_bound
import Theorems.hex_2d.hex_61.Thm_GlobalTheory_T_gramUnipotentStabilizer_bruhatCell_conj_root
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
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cov
open MeasureTheory Pointwise
namespace GlobalTheory.LoopV.Cov
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (ι : Type) [Fintype ι] (τ : ι → (K →+* ℂ)) (N : ℕ) (L U : Matrix (Fin N) (Fin N) K) (p : Point K N) (I : Ideal (𝓞 K)) (B : ℝ) (Bv : ι → ℝ), (∀ v a, τ v (star a) = starRingEnd ℂ (τ v a)) → (∀ w : InfinitePlace K, ∃! v, InfinitePlace.mk (τ v) = w) → finrank ℚ K = 2 * Fintype.card ι → IsLoUni L → IsUpUni U → EntIn ⊤ (L * ptMat p * U) → I ≠ ⊥ → 1 ≤ B → (∀ (t : ℕ) (A A' : Fin t → Fin N) (v : ι), ‖τ v (((L * ptMat p * U).submatrix A A').det)‖ ≤ Bv v) → ∏ v, max 1 (Bv v) ≤ B → ∃ Ω : Set (ι → roots (ptMat p) → ℂ), MeasurableSet Ω ∧ MeasureTheory.volume Ω ≤ ENNReal.ofReal ((|(discr K : ℝ)| ^ (1 / 2 : ℝ) * (4 * (N : ℝ) ^ 2) ^ (Fintype.card ι) * B ^ 4 * (Ideal.absNorm I : ℝ) * (N.factorial : ℝ) ^ (2 * Fintype.card ι)) ^ (N ^ 2)) ∧ ∀ c : ι → roots (ptMat p) → ℂ, ∃ a ∈ stabU (L * ptMat p * U), EntIn I (a - 1) ∧ (fun v (q : roots (ptMat p)) => ((U * a * U⁻¹).map (τ v) * ofRoots (roots (ptMat p)) (c v) : Matrix (Fin N) (Fin N) ℂ) q.1.1 q.1.2) ∈ Ω := by
  classical
  intro K _ _ _ ι _ τ N L U p I B Bv hstar hτ hrk hL hU hZ hI hB hBv hprod
  obtain ⟨hstab, hlie, hstabp, hliep⟩ := GlobalTheory.T.gramUnipotentStabilizer_bruhatCell_conj_root K N L U p hL hU
  have hUdet : IsUnit U.det := by rw [det_upUni hU]; exact isUnit_one
  have hZdet : (L * ptMat p * U).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, det_loUni hL, det_upUni hU, one_mul, mul_one]
    exact (GlobalTheory.LoopV.Cell.ptMat_det p).ne_zero
  have hRlt : ∀ q ∈ roots (ptMat p), q.1 < q.2 := by
    intro q hq
    simp only [roots, Finset.mem_filter] at hq
    exact hq.2.1
  have hsupp : ∀ x ∈ lieU (L * ptMat p * U), ∀ i j, (i, j) ∉ roots (ptMat p) →
      (U * x * U⁻¹) i j = 0 := fun x hx => (hliep _).1 ((hlie x).1 hx)
  have hτ' : ∀ w : InfinitePlace K, ∃ v, InfinitePlace.mk (τ v) = w := fun w => (hτ w).exists
  obtain ⟨Λ₀, hΛ₀⟩ := exists_lattice τ (L * ptMat p * U) U (roots (ptMat p)) ⊤
  obtain ⟨Ω₀, hΩ₀m, hΩ₀, hΩ₀v⟩ := GlobalTheory.T.gramUnipotentLieLattice_domain_volume_bound K ι τ N L U p B Bv hstar hτ hrk hL hU hZ hB hBv
    hprod Λ₀ hΛ₀
  obtain ⟨Λ', hΛ'⟩ := exists_lattice τ (L * ptMat p * U) U (roots (ptMat p))
    (Ideal.span {(N.factorial : 𝓞 K)} * I)
  have hle : Λ' ≤ Λ₀ := by
    intro c hc
    obtain ⟨x, hx, hxJ, hxc⟩ := (hΛ' c).1 hc
    refine (hΛ₀ c).2 ⟨x, hx, fun i j => ?_, hxc⟩
    obtain ⟨o, -, e⟩ := hxJ i j
    exact ⟨o, Submodule.mem_top, e⟩
  haveI hd₀ : DiscreteTopology Λ₀ := discrete_lattice τ hτ' U hUdet _ hRlt ⊤ Λ₀ (fun c hc => by
    obtain ⟨x, hx, hxT, hxc⟩ := (hΛ₀ c).1 hc
    exact ⟨x, hsupp x hx, hxT, hxc⟩)
  have hd' : DiscreteTopology Λ' := discrete_lattice τ hτ' U hUdet _ hRlt _ Λ' (fun c hc => by
    obtain ⟨x, hx, hxT, hxc⟩ := (hΛ' c).1 hc
    exact ⟨x, hsupp x hx, hxT, hxc⟩)
  haveI : Countable Λ₀ := GlobalTheory.LoopV.Cover.countable_of_discrete Λ₀

  have hJnorm : Ideal.absNorm (Ideal.span {(N.factorial : 𝓞 K)} * I) =
      N.factorial ^ (2 * Fintype.card ι) * Ideal.absNorm I := by
    rw [map_mul, Ideal.absNorm_span_singleton]
    congr 1
    have hcast : ((N.factorial : 𝓞 K)) = algebraMap ℤ (𝓞 K) (N.factorial : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, hrk, Int.natAbs_pow,
      Int.natAbs_natCast]
  have hcardJ : Nat.card (𝓞 K ⧸ (Ideal.span {(N.factorial : 𝓞 K)} * I)) =
      N.factorial ^ (2 * Fintype.card ι) * Ideal.absNorm I := by
    rw [← hJnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Finite (𝓞 K ⧸ (Ideal.span {(N.factorial : 𝓞 K)} * I)) := Nat.finite_of_card_ne_zero (by
    rw [hcardJ]
    exact mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero N))
      (Ideal.absNorm_eq_zero_iff.not.2 hI))
  have hch : ∀ c : Λ₀, ∃ x ∈ lieU (L * ptMat p * U), EntIn ⊤ x ∧
      ∀ v (q : roots (ptMat p)), (c : ι → roots (ptMat p) → ℂ) v q =
        τ v ((U * x * U⁻¹) q.1.1 q.1.2) := fun c => (hΛ₀ c).1 c.2
  choose X hXl hXT hXc using hch
  have hXT' : ∀ c i j, ∃ o : 𝓞 K, ((o : 𝓞 K) : K) = X c i j := fun c i j => by
    obtain ⟨o, -, e⟩ := hXT c i j
    exact ⟨o, e⟩
  choose o ho using hXT'
  let f : Λ₀ → (Fin N → Fin N → 𝓞 K ⧸ (Ideal.span {(N.factorial : 𝓞 K)} * I)) :=
    fun c i j => Ideal.Quotient.mk _ (o c i j)
  have hf : ∀ a b : Λ₀, f a = f b → (a : ι → roots (ptMat p) → ℂ) - b ∈ Λ' := by
    intro a b hab
    refine (hΛ' _).2 ⟨X a - X b, lieU_sub (hXl a) (hXl b), fun i j => ⟨o a i j - o b i j, ?_, ?_⟩,
      fun v q => ?_⟩
    · exact Ideal.Quotient.eq.1 (congrFun (congrFun hab i) j)
    · simp [ho]
    · rw [Pi.sub_apply, Pi.sub_apply, hXc a v q, hXc b v q, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.sub_apply, map_sub]
  obtain ⟨Ω', hΩ'm, hΩ', hΩ'v⟩ := fund_sub MeasureTheory.volume Λ₀ Λ' hle f hf Ω₀ hΩ₀m hΩ₀
  have hcardQ : (Nat.card (Fin N → Fin N → 𝓞 K ⧸ (Ideal.span {(N.factorial : 𝓞 K)} * I)) : ℝ) =
      ((N.factorial : ℝ) ^ (2 * Fintype.card ι) * (Ideal.absNorm I : ℝ)) ^ (N ^ 2) := by
    rw [Nat.card_fun, Nat.card_fun, hcardJ, Nat.card_fin]
    push_cast
    ring
  have hfin : MeasureTheory.volume Ω' ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΩ₀v)) hΩ'v

  have hconv : ∀ c ∈ Λ', ∀ x ∈ lieU (L * ptMat p * U),
      (∀ v (q : roots (ptMat p)), c v q = τ v ((U * x * U⁻¹) q.1.1 q.1.2)) →
      ∀ v, expT (ofRoots (roots (ptMat p)) (c v) - 1) = (U * expT x * U⁻¹).map (τ v) := by
    intro c _ x hx hxc v
    rw [ofRoots_sub_one (τ v) _ hRlt (U * x * U⁻¹) (hsupp x hx) (c v) (hxc v), expT_map,
      expT_conj U x hUdet]
  have hgrp := (GlobalTheory.T.exponential_unipotent_stabilizer K N (L * ptMat p * U) I hZdet)
  have htrans : ∀ a b c : Fin N, (a, b) ∈ roots (ptMat p) → (b, c) ∈ roots (ptMat p) →
      (a, c) ∈ roots (ptMat p) := fun a b c hab hbc =>
    roots_trans _ (GlobalTheory.LoopV.Cell.ptMat_det p).ne_zero hliep a b c hab hbc
  have hclos : ∀ x ∈ Λ', ∀ y ∈ Λ', ∃ z ∈ Λ', ∀ v,
      expT (ofRoots (roots (ptMat p)) (x v) - 1) * expT (ofRoots (roots (ptMat p)) (y v) - 1) =
        expT (ofRoots (roots (ptMat p)) (z v) - 1) := by
    intro x hx y hy
    obtain ⟨X₁, hX₁, hX₁J, hX₁c⟩ := (hΛ' x).1 hx
    obtain ⟨X₂, hX₂, hX₂J, hX₂c⟩ := (hΛ' y).1 hy
    obtain ⟨W, hW, hWJ, hWe⟩ := hgrp.2 X₁ hX₁ X₂ hX₂ hX₁J hX₂J
    have hz : (fun v (q : roots (ptMat p)) => τ v ((U * W * U⁻¹) q.1.1 q.1.2)) ∈ Λ' :=
      (hΛ' _).2 ⟨W, hW, hWJ, fun v q => rfl⟩
    refine ⟨_, hz, fun v => ?_⟩
    rw [hconv x hx X₁ hX₁ hX₁c v, hconv y hy X₂ hX₂ hX₂c v, hconv _ hz W hW (fun v q => rfl) v,
      ← Matrix.map_mul]
    congr 1
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hUdet]
    rw [← Matrix.mul_assoc (expT X₁), hWe]
  obtain ⟨Ω, hΩm, hΩv, hΩcov⟩ := GlobalTheory.T.exists_covering_set_exp_lie_lattice_rootGroup ι N (roots (ptMat p)) Λ' Ω' hRlt htrans hΩ'm hΩ'
    hfin hd' hclos
  refine ⟨Ω, hΩm, ?_, fun c => ?_⟩
  · rw [hΩv]
    refine hΩ'v.trans ?_
    calc (Nat.card (Fin N → Fin N → 𝓞 K ⧸ (Ideal.span {(N.factorial : 𝓞 K)} * I)) : ℝ≥0∞) *
          MeasureTheory.volume Ω₀
        ≤ (Nat.card (Fin N → Fin N → 𝓞 K ⧸ (Ideal.span {(N.factorial : 𝓞 K)} * I)) : ℝ≥0∞) *
          ENNReal.ofReal ((|(discr K : ℝ)| ^ (1 / 2 : ℝ)) ^ (N ^ 2) *
            ((4 * (N : ℝ) ^ 2) ^ (Fintype.card ι) * B ^ 4) ^ (N ^ 2)) := by gcongr
      _ = ENNReal.ofReal ((Nat.card (Fin N → Fin N → 𝓞 K ⧸
            (Ideal.span {(N.factorial : 𝓞 K)} * I)) : ℝ) *
          ((|(discr K : ℝ)| ^ (1 / 2 : ℝ)) ^ (N ^ 2) *
            ((4 * (N : ℝ) ^ 2) ^ (Fintype.card ι) * B ^ 4) ^ (N ^ 2))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = _ := by
          rw [hcardQ]
          congr 1
          ring
  · obtain ⟨x, hx, hxΩ⟩ := hΩcov c
    obtain ⟨X₁, hX₁, hX₁J, hX₁c⟩ := (hΛ' x).1 hx
    obtain ⟨hst, hI', -⟩ := hgrp.1 X₁ hX₁ hX₁J
    refine ⟨expT X₁, hst, hI', ?_⟩
    have h := hconv x hx X₁ hX₁ hX₁c
    simp only [h] at hxΩ
    exact hxΩ
end GlobalTheory.LoopV.Cov
