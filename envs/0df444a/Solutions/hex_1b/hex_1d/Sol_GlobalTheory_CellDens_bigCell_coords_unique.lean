-- Prove2me | solution 1 for GlobalTheory.CellDens.bigCell_coords_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:56.321132+00:00
-- url     : https://prove2.me/submissions/2338095b-013d-4695-9e06-e2785f57695d

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_b1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockUnitriangularFlagStatement
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_3b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselBigCellCoordinatesUnique
import Theorems.hex_73.hex_2a.Thm_GlobalTheory_CellDens_antidiag_unique
import Theorems.hex_65.hex_0a.Thm_GlobalTheory_CellDens_bigCell_support
import Theorems.hex_3c.hex_c5.Thm_GlobalTheory_CellDens_bigCell_entry
import Theorems.hex_b0.hex_29.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mul
import Theorems.hex_d9.hex_98.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_one
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_94.hex_ac.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_bc_mid_col
import Theorems.hex_9a.hex_79.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_bc_one_mid
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_46.hex_d7.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_mul
import Theorems.hex_27.hex_f5.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UHb_inv
import Theorems.hex_88.hex_57.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UWb_iff
import Theorems.hex_24.hex_ce.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_bc_mid_col
import Theorems.hex_e6.hex_7f.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_bc_one_mid
import Theorems.hex_22.hex_dc.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_bigCellFactor
import Theorems.hex_30.hex_c2.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mul
import Theorems.hex_d5.hex_a2.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_one
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_32.hex_37.Thm_Formalism_QuantumDeterminants_BruhatBigCell_col_hi
import Theorems.hex_86.hex_a7.Thm_Formalism_QuantumDeterminants_BruhatBigCell_col_lo
import Theorems.hex_13.hex_9a.Thm_Formalism_QuantumDeterminants_BruhatBigCell_mid_mid
import Theorems.hex_7e.hex_dc.Thm_GlobalTheory_T_unipotentRadical_block_unitriangular_flag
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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


section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.CellDens
private theorem lev_mono' (k r : ℕ) (i j : Fin (2 * r + k + 1)) (h : j.val ≤ i.val) :
    lev k r j ≤ lev k r i := by
  unfold lev
  split_ifs <;> omega
private theorem mul_apply_eq_one_apply_of_unitriangular_lev {k r : ℕ} {g h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : ∀ i j, lev k r j ≤ lev k r i → g i j = (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i j) (hh : ∀ i j, lev k r j ≤ lev k r i → h i j = (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i j) : ∀ i j, lev k r j ≤ lev k r i → (g * h) i j = (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i j := by
  intro i j hij
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hg i i le_rfl, hh i j hij, Matrix.one_apply_eq, one_mul]
  · intro m _ hmi
    by_cases hm : lev k r m ≤ lev k r i
    · rw [hg i m hm, Matrix.one_apply_ne (Ne.symm hmi), zero_mul]
    · have hmj : m ≠ j := by
        intro hmj'
        subst hmj'
        exact hm hij
      rw [hh m j (by omega), Matrix.one_apply_ne hmj, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi
private theorem isUnit_det_of_unitriangular_lev {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : ∀ i j, lev k r j ≤ lev k r i → g i j = (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i j) : IsUnit g.det := by
  have hbt : Matrix.BlockTriangular g id := by
    intro i j hij
    rw [hg i j (lev_mono' k r i j (le_of_lt hij)), Matrix.one_apply_ne (ne_of_gt hij : i ≠ j)]
  rw [Matrix.det_of_isUpperTriangular hbt]
  have hd : ∀ i, g i i = 1 := fun i => by rw [hg i i le_rfl, Matrix.one_apply_eq]
  simp [hd]
private theorem inv_apply_eq_one_apply_of_unitriangular_lev {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : ∀ i j, lev k r j ≤ lev k r i → g i j = (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i j) : ∀ i j, lev k r j ≤ lev k r i → g⁻¹ i j = (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i j := by
  have hbt : Matrix.BlockTriangular g (lev k r) := by
    intro i j hij
    rw [hg i j hij.le, Matrix.one_apply_ne]
    intro hij'
    subst hij'
    exact lt_irrefl _ hij
  have : Invertible g := Matrix.invertibleOfIsUnitDet g (isUnit_det_of_unitriangular_lev hg)
  have hbi := Matrix.blockTriangular_inv_of_blockTriangular hbt
  have hone : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (isUnit_det_of_unitriangular_lev hg)
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt | heq
  · rw [hbi hlt, Matrix.one_apply_ne]
    intro hij'
    subst hij'
    exact lt_irrefl _ hlt
  · rw [← hone, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hg j j le_rfl, Matrix.one_apply_eq, mul_one]
    · intro m _ hmj
      by_cases hm : lev k r m < lev k r i
      · rw [hbi hm, zero_mul]
      · rw [hg m j (by omega), Matrix.one_apply_ne hmj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
private theorem bigCell_mid_apply (k r : ℕ) (c : Fin r → ℂ) (m j : Fin (2 * r + k + 1)) (h1 : r ≤ j.val)
    (h2 : j.val ≤ r + k) : bigCell k r c 1 m j = if m = j then 1 else 0 := by
  by_cases hm : Formalism.FourierDecayAlt.P.TwoByOneBlock.mid k r m
  · exact Formalism.FourierDecayAlt.P.TwoByOneBlock.bc_one_mid c m j hm ⟨h1, h2⟩
  · rw [Formalism.FourierDecayAlt.P.TwoByOneBlock.bc_mid_col c 1 m j ⟨h1, h2⟩, dif_neg hm, if_neg]
    intro hmj
    subst hmj
    exact hm ⟨h1, h2⟩
private theorem bigCell_mul_bigCell_star (k r : ℕ) (x : Fin r → ℂ) (hx : ∀ a, x a ≠ 0) :
    bigCell k r x 1 * bigCell k r (fun a => star (x a)) 1 = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hj := j.isLt
  have hi := i.isLt
  by_cases h1 : j.val < r
  · obtain ⟨a, ha⟩ : ∃ a : Fin r, a.val = j.val := ⟨⟨j.val, h1⟩, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : Fin (2 * r + k + 1), p.val = 2 * r + k - j.val := ⟨⟨2 * r + k - j.val, by omega⟩, rfl⟩
    rw [Finset.sum_eq_single p]
    · rw [Formalism.QuantumDeterminants.BruhatBigCell.col_lo (fun a => star (x a)) 1 p j a ha.symm,
        Formalism.QuantumDeterminants.BruhatBigCell.col_hi x 1 i p a (by omega),
        if_pos (show p.val = 2 * r + k - a.val by omega)]
      by_cases hia : i.val = a.val
      · have hij : i = j := Fin.ext (by omega)
        rw [if_pos hia, hij, Matrix.one_apply_eq]
        show (star (x a))⁻¹ * star (x a) = 1
        exact inv_mul_cancel₀ (star_ne_zero.mpr (hx a))
      · rw [if_neg hia, zero_mul, Matrix.one_apply_ne (show i ≠ j from fun h => hia (by rw [h]; omega))]
    · intro m _ hm
      rw [Formalism.QuantumDeterminants.BruhatBigCell.col_lo (fun a => star (x a)) 1 m j a ha.symm,
        if_neg (show ¬ m.val = 2 * r + k - a.val from fun h' => hm (Fin.ext (by omega))), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases h2 : j.val ≤ r + k
    · rw [Finset.sum_eq_single j]
      · rw [bigCell_mid_apply k r (fun a => star (x a)) j j (by omega) h2, bigCell_mid_apply k r x i j (by omega) h2,
          if_pos (rfl : j = j), mul_one, Matrix.one_apply]
      · intro m _ hm
        rw [bigCell_mid_apply k r (fun a => star (x a)) m j (by omega) h2, if_neg hm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · obtain ⟨a, ha⟩ : ∃ a : Fin r, a.val = 2 * r + k - j.val := ⟨⟨2 * r + k - j.val, by omega⟩, rfl⟩
      obtain ⟨p, hp⟩ : ∃ p : Fin (2 * r + k + 1), p.val = a.val := ⟨⟨a.val, by omega⟩, rfl⟩
      rw [Finset.sum_eq_single p]
      · rw [Formalism.QuantumDeterminants.BruhatBigCell.col_hi (fun a => star (x a)) 1 p j a (by omega),
          Formalism.QuantumDeterminants.BruhatBigCell.col_lo x 1 i p a hp, if_pos hp]
        by_cases hia : i.val = 2 * r + k - a.val
        · have hij : i = j := Fin.ext (by omega)
          rw [if_pos hia, hij, Matrix.one_apply_eq]
          show x a * (star (star (x a)))⁻¹ = 1
          rw [star_star]
          exact mul_inv_cancel₀ (hx a)
        · rw [if_neg hia, zero_mul, Matrix.one_apply_ne (show i ≠ j from fun h => hia (by rw [h]; omega))]
      · intro m _ hm
        rw [Formalism.QuantumDeterminants.BruhatBigCell.col_hi (fun a => star (x a)) 1 m j a (by omega),
          if_neg (show ¬ m.val = a.val from fun h' => hm (Fin.ext (by omega))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
end GlobalTheory.CellDens
end

set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens
namespace GlobalTheory.CellDens
theorem _root_.solution : ∀ (k r : ℕ) (x y : Fin r → ℂ), (∀ a, x a ≠ 0) → (∀ a, y a ≠ 0) →
    ∀ n₁ ∈ Nset k r, ∀ n₂ ∈ Nset k r, ∀ n₁' ∈ Nset k r, ∀ n₂' ∈ Nset k r,
    ∀ m₁ ∈ Formalism.FourierDecayAlt.B2.UWb k r, ∀ m₂ ∈ Formalism.FourierDecayAlt.B2.UWb k r,
    n₁⁻¹ * bigCell k r x 1 * m₁ * n₁' = n₂⁻¹ * bigCell k r y 1 * m₂ * n₂' →
    n₁ = n₂ ∧ x = y ∧ m₁ = m₂ ∧ n₁' = n₂' := by
  intro k r x y hx hy n₁ hn₁ n₂ hn₂ n₁' hn₁' n₂' hn₂' m₁ hm₁ m₂ hm₂ h
  have hP : ∀ g ∈ Nset k r, ∀ i j, lev k r j ≤ lev k r i → g i j = (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i j := fun g hg => GlobalTheory.T.unipotentRadical_block_unitriangular_flag k r g hg
  obtain ⟨μ₁, hμ₁, rfl⟩ := (Formalism.FourierDecayAlt.P.TwoByOneBlock.UWb_iff m₁).1 hm₁
  obtain ⟨μ₂, hμ₂, rfl⟩ := (Formalism.FourierDecayAlt.P.TwoByOneBlock.UWb_iff m₂).1 hm₂
  rw [Matrix.mul_assoc n₁⁻¹, Matrix.mul_assoc n₂⁻¹, ← (Formalism.FourierDecayAlt.P.TwoByOneBlock.bigCellFactor k r x μ₁).1,
    ← (Formalism.FourierDecayAlt.P.TwoByOneBlock.bigCellFactor k r y μ₂).1] at h
  have hdet : ∀ g ∈ Nset k r, IsUnit g.det := fun g hg => isUnit_det_of_unitriangular_lev (hP g hg)
  have hA : IsUnit (bigCell k r x μ₁).det := by
    rw [(Formalism.FourierDecayAlt.P.TwoByOneBlock.bigCellFactor k r x μ₁).1, Matrix.det_mul]
    exact (Matrix.isUnit_det_of_right_inverse (bigCell_mul_bigCell_star k r x hx)).mul
      (Matrix.isUnit_det_of_right_inverse (B := Formalism.FourierDecayAlt.B2.embWb k r μ₁⁻¹) (by
        rw [← Formalism.FourierDecayAlt.P.TwoByOneBlock.emb_mul, Matrix.mul_nonsing_inv μ₁ (Formalism.FourierDecayAlt.P.TwoByOneBlock.UHb_inv hμ₁).1,
          Formalism.FourierDecayAlt.P.TwoByOneBlock.emb_one]))
  have key : (n₂ * n₁⁻¹) * bigCell k r x μ₁ = bigCell k r y μ₂ * (n₂' * n₁'⁻¹) := by
    calc (n₂ * n₁⁻¹) * bigCell k r x μ₁
        = n₂ * (n₁⁻¹ * bigCell k r x μ₁ * n₁') * n₁'⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv n₁' (hdet n₁' hn₁'), Matrix.mul_one]
      _ = n₂ * (n₂⁻¹ * bigCell k r y μ₂ * n₂') * n₁'⁻¹ := by rw [h]
      _ = bigCell k r y μ₂ * (n₂' * n₁'⁻¹) := by
          simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv n₂ (hdet n₂ hn₂), Matrix.one_mul]
  obtain ⟨hAB, hUA⟩ := antidiag_unique (lev k r) (2 * r) (n₂ * n₁⁻¹) (n₂' * n₁'⁻¹)
    (bigCell k r x μ₁) (bigCell k r y μ₂)
    (mul_apply_eq_one_apply_of_unitriangular_lev (hP n₂ hn₂) (inv_apply_eq_one_apply_of_unitriangular_lev (hP n₁ hn₁)))
    (mul_apply_eq_one_apply_of_unitriangular_lev (hP n₂' hn₂') (inv_apply_eq_one_apply_of_unitriangular_lev (hP n₁' hn₁')))
    (fun i j hij => bigCell_support k r x μ₁ i j hij) (fun i j hij => bigCell_support k r y μ₂ i j hij) key
  have hxy : x = y := by
    funext a
    have e := congrFun (congrFun hAB (esI k r a)) (eI k r a)
    rwa [bigCell_entry, bigCell_entry] at e
  have hμ : μ₁ = μ₂ := by
    ext p q
    have e := congrFun (congrFun hAB (Formalism.QuantumDeterminants.wI k r p)) (Formalism.QuantumDeterminants.wI k r q)
    rwa [Formalism.QuantumDeterminants.BruhatBigCell.mid_mid, Formalism.QuantumDeterminants.BruhatBigCell.mid_mid] at e
  have hinvA := Matrix.mul_nonsing_inv (bigCell k r x μ₁) hA
  have hinvA' := Matrix.nonsing_inv_mul (bigCell k r x μ₁) hA
  have hu1 : n₂ * n₁⁻¹ = 1 := by
    calc n₂ * n₁⁻¹ = (n₂ * n₁⁻¹) * bigCell k r x μ₁ * (bigCell k r x μ₁)⁻¹ := by
          rw [Matrix.mul_assoc (n₂ * n₁⁻¹), hinvA, Matrix.mul_one]
      _ = 1 := by rw [hUA, hinvA]
  have hn : n₁ = n₂ := by
    calc n₁ = (n₂ * n₁⁻¹) * n₁ := by rw [hu1, Matrix.one_mul]
      _ = n₂ := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul n₁ (hdet n₁ hn₁), Matrix.mul_one]
  have hAu' : bigCell k r x μ₁ * (n₂' * n₁'⁻¹) = bigCell k r x μ₁ := by
    calc bigCell k r x μ₁ * (n₂' * n₁'⁻¹) = bigCell k r y μ₂ * (n₂' * n₁'⁻¹) := by rw [hAB]
      _ = bigCell k r x μ₁ := by rw [← key, hUA]
  have hu1' : n₂' * n₁'⁻¹ = 1 := by
    calc n₂' * n₁'⁻¹ = (bigCell k r x μ₁)⁻¹ * (bigCell k r x μ₁ * (n₂' * n₁'⁻¹)) := by
          rw [← Matrix.mul_assoc, hinvA', Matrix.one_mul]
      _ = 1 := by rw [hAu', hinvA']
  have hn' : n₁' = n₂' := by
    calc n₁' = (n₂' * n₁'⁻¹) * n₁' := by rw [hu1', Matrix.one_mul]
      _ = n₂' := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul n₁' (hdet n₁' hn₁'), Matrix.mul_one]
  exact ⟨hn, hxy, by rw [hμ], hn'⟩
end GlobalTheory.CellDens
