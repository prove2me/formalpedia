-- Prove2me | solution 1 for GlobalTheory.OtherLoss.sum_eatI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:30.178541+00:00
-- url     : https://prove2.me/submissions/cb69f984-450e-42db-89b0-0094d2a8fc7a

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_b4.hex_9a.Def_Development_AutomorphicArithmetic_OrbitLabellings_TwoPowDvdSubOrAddOneOfOddAddOrderOfHP
import Definitions.hex_9a.hex_d0.Def_Development_AutomorphicArithmetic_OrbitLabellings_SumLogDivCubeLeOfTwoPowDvd
import Definitions.hex_75.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OtherLossSum
import Theorems.hex_22.hex_00.Thm_GlobalTheory_OtherLoss_nums
import Theorems.hex_48.hex_6b.Thm_GlobalTheory_OtherLoss_eatI_bound
import Theorems.hex_14.hex_d0.Thm_GlobalTheory_OtherLoss_eatX_bound
import Theorems.hex_78.hex_4b.Thm_GlobalTheory_OtherLoss_sum_cube_le
import Theorems.hex_e8.hex_57.Thm_Formalism_DivisionValues_primeLogSum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.OtherLoss
open Formalism.MainNotions.G
namespace GlobalTheory.OtherLoss
theorem _root_.solution {D : D7} {L : SizeData₂ D} (h : SizesAt L) {K : Consts} {c : ErrC} (h1 : K.dl1 = 5) (h2 : K.dl2 = 4)
    (h3 : c.c6 = 12) {j : ℕ} (hj : j ∈ SizeData₂.lifts D) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ L.sc.X'' D.R.n) :
    ∑ p ∈ S, |EatI L K c j p| * Real.log p ≤ 424 * L.B0 := by
  obtain ⟨-, -, -, hX, -, -, hLη, -, h2x, -, -, hw0⟩ := nums h
  have hx1 := L.sc.one_lt_alt
  have hb : 0 < L.sc.b := Real.exp_pos _
  have hL : 1 ≤ L.sc.L := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
  have hmn := D.R.two_le_m
  have hm : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (by omega : 1 ≤ D.R.m)
  have hη := L.etaSz_pos
  have hX0 : 0 ≤ L.sc.X'' D.R.n := div_nonneg (mul_nonneg (by linarith) hb.le) hw0.le
  have hXb : L.sc.X'' D.R.n ≤ L.sc.b := (le_mul_of_one_le_right hX0 (by linarith)).trans hX
  have hB : L.B0 = D.R.f * D.R.m * L.sc.b * L.sc.L := rfl
  have hcard : (S.card : ℝ) ≤ L.sc.X'' D.R.n := by
    have a : S ⊆ Finset.Icc 1 ⌊L.sc.X'' D.R.n⌋₊ := fun p hp =>
      Finset.mem_Icc.2 ⟨(hS p hp).1.pos, Nat.le_floor (hS p hp).2⟩
    have a2 := Finset.card_le_card a
    rw [Nat.card_Icc, Nat.add_sub_cancel] at a2
    exact le_trans (by exact_mod_cast a2) (Nat.floor_le hX0)
  have hM := Formalism.DivisionValues.primeLogSum L.sc.b (by linarith) S (fun p hp => ⟨(hS p hp).1, (hS p hp).2.trans hXb⟩)
  have hlogb : Real.log L.sc.b = L.sc.L := Real.log_exp _
  have hl4 : Real.log 4 ≤ 2 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have pt : ∀ p ∈ S, |EatI L K c j p| * Real.log p ≤
      (126 * (D.R.f * D.R.m * L.sc.b) * (Real.log p / p) +
        9 * (D.R.f * L.sc.b) * (D.R.k * if IsCs D p then Real.log p / (p : ℝ) ^ 3 else 0)) +
        70 * (D.R.f * L.etaSz * L.sc.L) := fun p hp => by
    have b1 := eatI_bound h h1 h2 h3 hj (hS p hp).1.two_le ((hS p hp).2.trans hXb)
    have b2 := eatX_bound h h3 hj (hS p hp).1.two_le
    have b3 : |EatI L K c j p| ≤ |EatI L K c j p - EatX L c j p| + |EatX L c j p| := by
      simpa using abs_add_le (EatI L K c j p - EatX L c j p) (EatX L c j p)
    have b4 := mul_le_mul_of_nonneg_right b3 (Real.log_natCast_nonneg p)
    linarith
  refine (Finset.sum_le_sum pt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hB]
  have a0 := mul_le_mul_of_nonneg_left (sum_cube_le h S fun p hp => (hS p hp).1)
    (by positivity : 0 ≤ 9 * (D.R.f * L.sc.b))
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast hmn
  have a4 := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ D.R.f * L.sc.b * L.sc.L)
  have a5 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ D.R.f * L.sc.b)
  have a1 : 126 * (D.R.f * D.R.m * L.sc.b) * ∑ p ∈ S, Real.log p / p ≤ 126 * (D.R.f * D.R.m * L.sc.b) * (3 * L.sc.L) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a2 : (S.card : ℝ) * L.etaSz ≤ L.sc.b := (mul_le_mul_of_nonneg_right hcard hη.le).trans hX
  have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 70 * (D.R.f * L.sc.L))
  have a6 : 0 ≤ D.R.f * L.sc.b * L.sc.L := by positivity
  linarith
end GlobalTheory.OtherLoss
