-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_chart_mem_0c0a8991b863
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T01:43:56.285169+00:00
-- url     : https://prove2.me/submissions/9a73c16a-fdd1-4651-8cb3-d4a020f1f9f9

import Mathlib
import Definitions.hex_3f.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDiagonalSectionDifference
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Definitions.hex_5b.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSerreGraded
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMultigradedHilbertPolynomial
import Definitions.hex_84.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEventualPolynomial
import Definitions.hex_36.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftDegreePolynomial
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_e3.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GradedSpanProducts
import Definitions.hex_56.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDiagonalSectionDifference
import Theorems.hex_46.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_pc_mul_6eb7d7e5d6d2
import Theorems.hex_0d.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_pc_pow_c60e5a99426a
import Theorems.hex_51.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_pc_natCast_mul_538b49626f01
import Theorems.hex_85.hex_62.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_pc_intCast_mul_cf6974f86d79
import Theorems.hex_d6.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_segre_mem_41d3369957e7
import Theorems.hex_ca.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_rt_mul_segre_d8301e814c76
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_b0.hex_a1.Thm_UpperTheory_Reformulated_B_GradedSpanProducts_pc_mul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.DiagonalSectionDifference
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
open Classical
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.DiagonalSectionDifference
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {x : Ω}
    (hx : x ∈ chartRingQ y c) :
    ∃ N : ℕ, 0 < N ∧ ∃ D : ℕ, ∀ e, D ≤ e → (N : Ω) * x * segre y c ^ e ∈ pc (sw y) e := by
  have hWp : ∀ e, segre y c ^ e ∈ pc (sw y) e := fun e => by simpa using pc_pow _ (segre_mem y c) e
  rw [chartRingQ] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨1, one_pos, 1, fun e he => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le he
    have h1 : SectionsDimZero.rt y c p * segre y c ∈ pc (sw y) 1 := by
      rw [rt_mul_segre y c hc]; exact segre_mem y _
    have h2 := pc_mul _ h1 (hWp e)
    rw [Nat.cast_one, one_mul, pow_add, pow_one, ← mul_assoc]
    exact h2
  | algebraMap r =>
    refine ⟨r.den, r.den_pos, 0, fun e _ => ?_⟩
    have hd : (r.den : Ω) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have h : (r.den : Ω) * algebraMap ℚ Ω r = (r.num : Ω) := by
      rw [eq_ratCast, Rat.cast_def]; field_simp
    rw [h]; exact pc_intCast_mul _ _ (hWp e)
  | add x z _ _ hx hz =>
    obtain ⟨N1, hN1, D1, h1⟩ := hx
    obtain ⟨N2, hN2, D2, h2⟩ := hz
    refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, max D1 D2, fun e he => ?_⟩
    have e1 := pc_natCast_mul _ N2 (h1 e (le_of_max_le_left he))
    have e2 := pc_natCast_mul _ N1 (h2 e (le_of_max_le_right he))
    convert add_mem e1 e2 using 1
    push_cast; ring
  | mul x z _ _ hx hz =>
    obtain ⟨N1, hN1, D1, h1⟩ := hx
    obtain ⟨N2, hN2, D2, h2⟩ := hz
    refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, D1 + D2, fun e he => ?_⟩
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le he
    have h := pc_mul _ (h1 D1 le_rfl) (h2 (D2 + e') (Nat.le_add_right _ _))
    rw [show D1 + D2 + e' = D1 + (D2 + e') by ring]
    convert h using 1
    push_cast; ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.DiagonalSectionDifference
