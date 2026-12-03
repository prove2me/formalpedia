-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixed_proof_2f9bf724bf71
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:46:05.448297+00:00
-- url     : https://prove2.me/submissions/00c72bcb-1b00-43a9-a5b4-b964606a1d2f

import Mathlib
import Definitions.hex_93.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionMixed
import Definitions.hex_cc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BirationalYPt
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_c1.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionMixed
import Theorems.hex_e8.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isMultiHomog_coordProd_c86928514431
import Theorems.hex_89.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_aeval_coordProd_b436baa30d7e
import Theorems.hex_7d.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_aeval_eq_zero_of_mem_50a393583381
import Theorems.hex_64.hex_17.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_coord_ne_zero_64fc525171a5
import Theorems.hex_a6.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_exists_chartForm_a0c63650fc09
import Theorems.hex_8e.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_le_of_chartLat_66d1ae87eb99
import Theorems.hex_f4.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isNefBigDatum_zcomb_01e8a87b3910
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_b9.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FsLineLevi_proof_536c23856f50
import Theorems.hex_e3.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FsLineSmooth_proof_04d97fb10246
import Theorems.hex_99.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_proof_cbc4c0b8ad90
import Theorems.hex_87.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G2_proof_817990bc0a7e
import Theorems.hex_f2.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KodairaSection_proof_9228204bf4b3
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_28.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbSemipos_proof_97a0ed3a5d4c
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_87.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftNefBig_proof_8a995ef75a12
import Theorems.hex_77.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Inter_R1_proof_5e729333b915
import Theorems.hex_bc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityAdditive_proof_017e746c1ac6
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
import Theorems.hex_e0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_SpecIntHeightFormula_proof_48f03df5f831
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_09.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_coord_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open SmallSectionMixedAlt
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SmallSectionMixed
theorem _root_.solution (hG4 : G4.Statement) (hG41 : ArithmeticVolumeDimensionOne.Statement)
    (hD : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement) (hB : NefPlusAmpleDegree.Statement) :
    SmallSectionMixed.Statement := by
  intro K _ ι _ P P0 d M H p q II hII hd hP hP0 hMs hMn hMc hHa hHs hHm hHc hp htop
  obtain ⟨Ω, _, y, rfl, hbir⟩ := BirationalModelExists.proof K ι P d hP
  have hinj : Function.Injective (algebraMap ℤ Ω) := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hmem : (C m : MRing ι) ∈ mCoordIdeal y := by
      rw [mCoordIdeal, RingHom.mem_ker, mConeMap, aeval_C, MvPolynomial.algebraMap_apply, hm, map_zero]
    have h2 : m ∈ (mCoordIdeal y).comap (C : ℤ →+* MRing ι) := hmem
    rw [show (mCoordIdeal y).comap (C : ℤ →+* MRing ι) = ⊥ from hP.2.2.1] at h2
    exact (Ideal.mem_bot).1 h2
  have : CharZero Ω := charZero_of_injective_algebraMap hinj
  set N := HermLine.zcomb M H (q : ℤ) (p : ℤ) with hNdef
  obtain ⟨n, s, hn, hsL, hs0, c, hc, hbd⟩ : ∃ (n : ℕ) (s : Ω), 1 ≤ n ∧ s ∈ chartLat y N.a n ∧ s ≠ 0 ∧
      ∃ c : ℝ, c < 1 ∧ IsBoundedH (mCoordIdeal y) y N n c s := by
    obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
    have hN := isNefBigDatum_zcomb hD hB hP hP0 hMs hMn hMc hHa hHs hHc hp (q := q)
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · subst h0
      exact hG41 K ι Ω y N P0 II hII hP hbir hN htop
    · exact hG4 K ι Ω y D N P0 II h0 hII hP hbir hN htop
  choose c0 hc0 using hP.2.1.2.2
  have hy0 : ∀ k, y ⟨k, c0 k⟩ ≠ 0 := fun k => coord_ne_zero y (hc0 k)
  obtain ⟨d0, δ0, e0, he0, hδ0, hv0⟩ := exists_chartForm y N.a n hsL c0 hy0
  have hg0 : aeval y (∏ k, (X ⟨k, c0 k⟩ : MRing ι) ^ d0 k) ≠ 0 := by
    rw [aeval_coordProd]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hy0 k)
  have hfg : aeval y e0 = s * aeval y (∏ k, (X ⟨k, c0 k⟩ : MRing ι) ^ d0 k) := by
    rw [aeval_coordProd, hv0]
  have hdeg : ∀ k, (δ0 k : ℤ) = d0 k + n * N.a k := fun k => by rw [hδ0 k]; ring
  refine ⟨n, e0, ∏ k, (X ⟨k, c0 k⟩ : MRing ι) ^ d0 k, hn, ⟨δ0, d0, he0, isMultiHomog_coordProd c0 d0, ?_, ?_, ?_⟩,
    divCycle_le_of_chartLat hP.2.1.1 hsL hs0 he0 (isMultiHomog_coordProd c0 d0) hdeg hfg hg0, ?_⟩
  · exact fun h => (by rw [hfg]; exact mul_ne_zero hs0 hg0 : aeval y e0 ≠ 0) (aeval_eq_zero_of_mem y h)
  · exact fun h => hg0 (aeval_eq_zero_of_mem y h)
  · intro k
    rw [hδ0 k]
    simp only [hNdef, HermLine.zcomb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · intro z hz
    have h1 := hbd δ0 d0 e0 _ z he0 (isMultiHomog_coordProd c0 d0) hdeg hfg hz
    have hh : (HermLine.zcomb M H ((n * q : ℕ) : ℤ) ((n * p : ℕ) : ℤ)).h z = N.h z ^ n := by
      simp only [hNdef, HermLine.zcomb, zpow_natCast]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q n, mul_comm p n]
    rw [hh]
    have hX : 0 ≤ ‖eval z (map (Int.castRingHom ℂ) (∏ k, (X ⟨k, c0 k⟩ : MRing ι) ^ d0 k))‖ * N.h z ^ n :=
      mul_nonneg (norm_nonneg _) (pow_nonneg (N.pos z hz.1).le n)
    rw [mul_assoc] at h1
    nlinarith
end SmallSectionMixed
end GroundTheory.Heights₂.Heights.HilbertSamuel
