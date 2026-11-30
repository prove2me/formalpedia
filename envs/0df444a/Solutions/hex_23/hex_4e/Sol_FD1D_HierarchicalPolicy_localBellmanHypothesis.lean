-- Prove2me | solution 1 for FD1D.HierarchicalPolicy.localBellmanHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:48:39.284649+00:00
-- url     : https://prove2.me/submissions/78ef8dd8-3b1b-4396-9eb2-d8c72d3e60e0

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_13.hex_25.Thm_FD1D_HierarchicalPolicy_hazard_pos
import Theorems.hex_c4.hex_2d.Thm_FD1D_HierarchicalPolicy_discrepancy_eq_local
import Theorems.hex_5e.hex_4c.Thm_FD1D_HierarchicalPolicy_discrepancy_leftChild
import Theorems.hex_0a.hex_bc.Thm_FD1D_HierarchicalPolicy_discrepancy_rightChild
import Theorems.hex_5a.hex_14.Thm_FD1D_HierarchicalPolicy_discrepancy_div_hazard_le_half
import Theorems.hex_fd.hex_30.Thm_FD1D_BellmanCertificate_DPoly_coeffs_ofNat
import Theorems.hex_90.hex_ce.Thm_FD1D_BellmanCertificate_DPoly_coeffs_one
import Theorems.hex_57.hex_82.Thm_FD1D_BellmanCertificate_DPoly_coeffs_zero
import Theorems.hex_cd.hex_d6.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_cons
import Theorems.hex_85.hex_dd.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_nil
import Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
import Theorems.hex_db.hex_57.Thm_FD1D_BellmanCertificate_DPoly_eval_zero
import Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
import Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
import Theorems.hex_bc.hex_fa.Thm_FD1D_BellmanCertificate_eval1_neg
import Theorems.hex_ae.hex_e1.Thm_FD1D_BellmanCertificate_eval1_one
import Theorems.hex_ef.hex_34.Thm_FD1D_BellmanCertificate_eval1_pow
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
import Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
import Theorems.hex_8e.hex_32.Thm_FD1D_BellmanCertificate_eval2_neg
import Theorems.hex_03.hex_3b.Thm_FD1D_BellmanCertificate_eval2_one
import Theorems.hex_83.hex_ef.Thm_FD1D_BellmanCertificate_eval2_pow
import Theorems.hex_0b.hex_88.Thm_FD1D_BellmanCertificate_eval2_zero
import Theorems.hex_7b.hex_a3.Thm_FD1D_BellmanCertificate_eval3_U
import Theorems.hex_a4.hex_e7.Thm_FD1D_BellmanCertificate_eval3_V
import Theorems.hex_ff.hex_53.Thm_FD1D_BellmanCertificate_eval3_Z
import Theorems.hex_86.hex_55.Thm_FD1D_BellmanCertificate_eval3_add
import Theorems.hex_34.hex_4a.Thm_FD1D_BellmanCertificate_eval3_fifty
import Theorems.hex_c5.hex_90.Thm_FD1D_BellmanCertificate_eval3_four
import Theorems.hex_e4.hex_ab.Thm_FD1D_BellmanCertificate_eval3_mul
import Theorems.hex_2e.hex_01.Thm_FD1D_BellmanCertificate_eval3_neg
import Theorems.hex_27.hex_74.Thm_FD1D_BellmanCertificate_eval3_one
import Theorems.hex_2b.hex_45.Thm_FD1D_BellmanCertificate_eval3_pow
import Theorems.hex_d5.hex_66.Thm_FD1D_BellmanCertificate_eval3_seven
import Theorems.hex_c7.hex_08.Thm_FD1D_BellmanCertificate_eval3_sixHundred
import Theorems.hex_d4.hex_a7.Thm_FD1D_BellmanCertificate_eval3_sub
import Theorems.hex_7e.hex_76.Thm_FD1D_BellmanCertificate_eval3_three
import Theorems.hex_1b.hex_a1.Thm_FD1D_BellmanCertificate_eval3_twelve
import Theorems.hex_16.hex_4e.Thm_FD1D_BellmanCertificate_eval3_twentyFive
import Theorems.hex_bf.hex_d6.Thm_FD1D_BellmanCertificate_eval3_two
import Theorems.hex_99.hex_fb.Thm_FD1D_BellmanCertificate_eval3_zero
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_b0.hex_de.Thm_FD1D_LocalHazard_D_ne_zero
import Theorems.hex_04.hex_01.Thm_FD1D_LocalHazard_N_add_two_mul_a_ne_zero
import Theorems.hex_6e.hex_5d.Thm_FD1D_LocalHazard_N_nonneg
import Theorems.hex_b3.hex_8d.Thm_FD1D_LocalHazard_V_div_h_le
import Theorems.hex_5a.hex_82.Thm_FD1D_LocalHazard_V_eq
import Theorems.hex_94.hex_0f.Thm_FD1D_LocalHazard_V_nonneg
import Theorems.hex_fa.hex_b9.Thm_FD1D_LocalHazard_count_add_a_pos
import Theorems.hex_b8.hex_e9.Thm_FD1D_LocalHazard_hL_eq_h_add_V_add_w
import Theorems.hex_85.hex_de.Thm_FD1D_LocalHazard_hL_pos
import Theorems.hex_ed.hex_4a.Thm_FD1D_LocalHazard_hR_eq_h_add_V_sub_w
import Theorems.hex_50.hex_81.Thm_FD1D_LocalHazard_hR_pos
import Theorems.hex_ba.hex_ef.Thm_FD1D_LocalHazard_tL_eq
import Theorems.hex_92.hex_11.Thm_FD1D_LocalHazard_tR_eq
import Theorems.hex_71.hex_20.Thm_FD1D_LocalHazard_w_sq_eq
import Theorems.hex_26.hex_00.Thm_FD1D_local_bellman_inequality
import Theorems.hex_28.hex_09.Thm_FD1D_nodeMass_pos
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_ofNat
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_one
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_const
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_add
attribute [local simp] FD1D.BellmanCertificate.eval1_mul
attribute [local simp] FD1D.BellmanCertificate.eval1_neg
attribute [local simp] FD1D.BellmanCertificate.eval1_one
attribute [local simp] FD1D.BellmanCertificate.eval1_pow
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval2_add
attribute [local simp] FD1D.BellmanCertificate.eval2_mul
attribute [local simp] FD1D.BellmanCertificate.eval2_neg
attribute [local simp] FD1D.BellmanCertificate.eval2_one
attribute [local simp] FD1D.BellmanCertificate.eval2_pow
attribute [local simp] FD1D.BellmanCertificate.eval2_zero
attribute [local simp] FD1D.BellmanCertificate.eval3_U
attribute [local simp] FD1D.BellmanCertificate.eval3_V
attribute [local simp] FD1D.BellmanCertificate.eval3_Z
attribute [local simp] FD1D.BellmanCertificate.eval3_add
attribute [local simp] FD1D.BellmanCertificate.eval3_fifty
attribute [local simp] FD1D.BellmanCertificate.eval3_four
attribute [local simp] FD1D.BellmanCertificate.eval3_mul
attribute [local simp] FD1D.BellmanCertificate.eval3_neg
attribute [local simp] FD1D.BellmanCertificate.eval3_one
attribute [local simp] FD1D.BellmanCertificate.eval3_pow
attribute [local simp] FD1D.BellmanCertificate.eval3_seven
attribute [local simp] FD1D.BellmanCertificate.eval3_sixHundred
attribute [local simp] FD1D.BellmanCertificate.eval3_sub
attribute [local simp] FD1D.BellmanCertificate.eval3_three
attribute [local simp] FD1D.BellmanCertificate.eval3_twelve
attribute [local simp] FD1D.BellmanCertificate.eval3_twentyFive
attribute [local simp] FD1D.BellmanCertificate.eval3_two
attribute [local simp] FD1D.BellmanCertificate.eval3_zero
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.weightedLevel_zero


attribute [local simp] FD1D.HierarchicalPolicy.hazard_root
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_root
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_rightChild
section
namespace FD1D
noncomputable section
namespace HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
private theorem parent_local_data
    (I : AggregatedInventory L m) {a : ℝ} (_ha : 0 < a)
    (d : ℕ) (hdL : d < L) (v : DyadicNode d) :
    let x := I.count (d + 1) (leftChild v)
    let y := I.count (d + 1) (rightChild v)
    inventory I d v = N x y ∧
      deletionMass I a d v = q (hazard I a d v) x y := by
  dsimp
  have hc := I.count_children d hdL v
  constructor <;> simp [inventory, deletionMass, N, q, hc]
private theorem child_denominator_left
    {a h : ℝ} {x y : ℕ} (ha : 0 < a) :
    2 * ((x : ℝ) + a) * hL a h x y =
      h * N x y + 2 * a * (h + V a h x y) := by
  by_cases hxy : x + y = 0
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst x
    subst y
    simp [hL, hR, V, N]
  · rw [V_eq ha]
    simp only [hL, if_neg hxy]
    field_simp [D_ne_zero ha hxy]
    unfold D N
    ring
private theorem child_denominator_right
    {a h : ℝ} {x y : ℕ} (ha : 0 < a) :
    2 * ((y : ℝ) + a) * hR a h x y =
      h * N x y + 2 * a * (h + V a h x y) := by
  by_cases hxy : x + y = 0
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst x
    subst y
    simp [hL, hR, V, N]
  · rw [V_eq ha]
    simp only [hR, if_neg hxy]
    field_simp [D_ne_zero ha hxy]
    unfold D N
    ring
private theorem childY_left_normalized
    {a h p : ℝ} {x y : ℕ} (ha : 0 < a) (hh : 0 < h) :
    (p / 2 / ((x : ℝ) + a)) / hL a h x y =
      (N x y / a + ((p - N x y * h) / a) / h) /
        (N x y / a + 2 + 2 * (V a h x y / h)) := by
  have hV : 0 ≤ V a h x y := V_nonneg ha hh.le
  have hC :
      0 < h * N x y + 2 * a * (h + V a h x y) := by
    have hN := N_nonneg x y
    have hah : 0 < 2 * a * h := by positivity
    nlinarith [mul_nonneg hh.le hN, mul_nonneg ha.le hV]
  have hxa : 0 < (x : ℝ) + a := count_add_a_pos ha x
  have hhL : 0 < hL a h x y := hL_pos ha hh
  calc
    (p / 2 / ((x : ℝ) + a)) / hL a h x y =
        p / (2 * ((x : ℝ) + a) * hL a h x y) := by
      field_simp [hxa.ne', hhL.ne']
    _ = p / (h * N x y + 2 * a * (h + V a h x y)) := by
      rw [child_denominator_left ha]
    _ = (N x y / a + ((p - N x y * h) / a) / h) /
        (N x y / a + 2 + 2 * (V a h x y / h)) := by
      have hnum :
          N x y / a + ((p - N x y * h) / a) / h =
            p / (a * h) := by
        field_simp [ha.ne', hh.ne']
        ring
      have hden :
          N x y / a + 2 + 2 * (V a h x y / h) =
            (h * N x y + 2 * a * (h + V a h x y)) / (a * h) := by
        field_simp [ha.ne', hh.ne']
        ring
      rw [hnum, hden]
      field_simp [ha.ne', hh.ne', hC.ne']
private theorem childY_right_normalized
    {a h p : ℝ} {x y : ℕ} (ha : 0 < a) (hh : 0 < h) :
    (p / 2 / ((y : ℝ) + a)) / hR a h x y =
      (N x y / a + ((p - N x y * h) / a) / h) /
        (N x y / a + 2 + 2 * (V a h x y / h)) := by
  have hV : 0 ≤ V a h x y := V_nonneg ha hh.le
  have hC :
      0 < h * N x y + 2 * a * (h + V a h x y) := by
    have hN := N_nonneg x y
    have hah : 0 < 2 * a * h := by positivity
    nlinarith [mul_nonneg hh.le hN, mul_nonneg ha.le hV]
  have hya : 0 < (y : ℝ) + a := count_add_a_pos ha y
  have hhR : 0 < hR a h x y := hR_pos ha hh
  calc
    (p / 2 / ((y : ℝ) + a)) / hR a h x y =
        p / (2 * ((y : ℝ) + a) * hR a h x y) := by
      field_simp [hya.ne', hhR.ne']
    _ = p / (h * N x y + 2 * a * (h + V a h x y)) := by
      rw [child_denominator_right ha]
    _ = (N x y / a + ((p - N x y * h) / a) / h) /
        (N x y / a + 2 + 2 * (V a h x y / h)) := by
      have hnum :
          N x y / a + ((p - N x y * h) / a) / h =
            p / (a * h) := by
        field_simp [ha.ne', hh.ne']
        ring
      have hden :
          N x y / a + 2 + 2 * (V a h x y / h) =
            (h * N x y + 2 * a * (h + V a h x y)) / (a * h) := by
        field_simp [ha.ne', hh.ne']
        ring
      rw [hnum, hden]
      field_simp [ha.ne', hh.ne', hC.ne']
end HierarchicalPolicy
end
end FD1D
end

set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
namespace FD1D.HierarchicalPolicy
theorem _root_.solution
    (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) :
    LocalBellmanHypothesis I a := by
  intro d hdL v
  let x := I.count (d + 1) (leftChild v)
  let y := I.count (d + 1) (rightChild v)
  let h := hazard I a d v
  let p := intervalMass d v
  let tt := discrepancy I a d v
  let s := inventory I d v / a
  let r := tt / h
  let vv := V a h x y / h
  let ww := w a h x y / h
  have hh : 0 < h := hazard_pos I ha hm d (by omega) v
  have hN : 0 ≤ inventory I d v := Nat.cast_nonneg _
  have hcount : inventory I d v = N x y :=
    (parent_local_data I ha d hdL v).1
  have hs : 0 ≤ s := div_nonneg hN ha.le
  have hrUpper : r ≤ 1 / 2 :=
    discrepancy_div_hazard_le_half I ha hm d (by omega) v
  have hp : 0 < p := nodeMass_pos d v
  have htt :
      tt = (p - inventory I d v * h) / a := by
    rfl
  have hrLower : -s < r := by
    dsimp only [r, s]
    rw [htt]
    field_simp [ha.ne', hh.ne']
    nlinarith
  have hV0 : 0 ≤ V a h x y := V_nonneg ha hh.le
  have hv0 : 0 ≤ vv := div_nonneg hV0 hh.le
  have hvUpper : vv ≤ s / 2 := by
    calc
      vv ≤ N x y / (2 * a) :=
        V_div_h_le (x := x) (y := y) ha hh
      _ = s / 2 := by
        dsimp only [s]
        rw [hcount]
        ring
  have hwSq : ww ^ 2 = normalizedW s vv := by
    dsimp only [ww, vv, s]
    rw [hcount, normalizedW, div_pow, w_sq_eq ha]
    field_simp [ha.ne', hh.ne', N_add_two_mul_a_ne_zero ha x y]
  have htNorm : tt = h * r := by
    dsimp only [r]
    field_simp [hh.ne']
  have hy :
      bellmanY I a d v = (s + r) / (s + 1) := by
    rw [bellmanY, regularizedMass]
    dsimp only [r, s]
    rw [htt]
    dsimp only [p, h]
    field_simp [ha.ne',
      (hazard_pos I ha hm d (by omega) v).ne']
    ring
  have hhL :
      hazard I a (d + 1) (leftChild v) =
        h * (1 + vv + ww) := by
    rw [hazard_leftChild, hL_eq_h_add_V_add_w]
    dsimp only [vv, ww]
    field_simp [hh.ne']
    ring
  have hhR :
      hazard I a (d + 1) (rightChild v) =
        h * (1 + vv - ww) := by
    rw [hazard_rightChild, hR_eq_h_add_V_sub_w]
    dsimp only [vv, ww]
    field_simp [hh.ne']
    ring
  have htL :
      discrepancy I a (d + 1) (leftChild v) =
        h * (r / 2 + ww) := by
    rw [discrepancy_leftChild I ha d hdL v, tL_eq ha]
    rw [← discrepancy_eq_local I ha d hdL v]
    dsimp only [r, ww, tt]
    field_simp [hh.ne']
    ring
  have htR :
      discrepancy I a (d + 1) (rightChild v) =
        h * (r / 2 - ww) := by
    rw [discrepancy_rightChild I ha d hdL v, tR_eq ha]
    rw [← discrepancy_eq_local I ha d hdL v]
    dsimp only [r, ww, tt]
    field_simp [hh.ne']
    ring
  have hyL :
      bellmanY I a (d + 1) (leftChild v) =
        (s + r) / (s + 2 + 2 * vv) := by
    rw [bellmanY, regularizedMass, inventory, hazard_leftChild,
      intervalMass_leftChild]
    change
      (p / 2 / ((x : ℝ) + a)) / hL a h x y =
        (s + r) / (s + 2 + 2 * vv)
    dsimp only [r, s, vv]
    rw [htt, hcount]
    exact childY_left_normalized ha hh
  have hyR :
      bellmanY I a (d + 1) (rightChild v) =
        (s + r) / (s + 2 + 2 * vv) := by
    rw [bellmanY, regularizedMass, inventory, hazard_rightChild,
      intervalMass_rightChild]
    change
      (p / 2 / ((y : ℝ) + a)) / hR a h x y =
        (s + r) / (s + 2 + 2 * vv)
    dsimp only [r, s, vv]
    rw [htt, hcount]
    exact childY_right_normalized ha hh
  have hZL :
      regularizedMass I a (d + 1) (leftChild v) =
        bellmanY I a (d + 1) (leftChild v) *
          hazard I a (d + 1) (leftChild v) := by
    rw [bellmanY]
    exact (div_mul_cancel₀ _
      (hazard_pos I ha hm (d + 1) (by omega) (leftChild v)).ne').symm
  have hZR :
      regularizedMass I a (d + 1) (rightChild v) =
        bellmanY I a (d + 1) (rightChild v) *
          hazard I a (d + 1) (rightChild v) := by
    rw [bellmanY]
    exact (div_mul_cancel₀ _
      (hazard_pos I ha hm (d + 1) (by omega) (rightChild v)).ne').symm
  have hlocal := FD1D.local_bellman_inequality
    hs hrLower hrUpper hv0 hvUpper hwSq htNorm hy hhL hhR htL htR
    hyL hyR hZL hZR
  dsimp only [h, tt] at hlocal
  simpa [childAverage, bellmanValue, bellmanFunction, bellmanWeight,
    FD1D.B, FD1D.d, ge_iff_le, div_eq_mul_inv, mul_comm] using hlocal
end FD1D.HierarchicalPolicy
