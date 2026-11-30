-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.upcrossing_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:19:03.587515+00:00
-- url     : https://prove2.me/submissions/e02cb009-b198-4f9b-bd8a-571c18f66c4c

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Theorems.hex_63.hex_32.Thm_HumanVerification_CauchyCrofton_inner_vtx_ge_of_between
import Theorems.hex_56.hex_21.Thm_HumanVerification_CauchyCrofton_vtx_periodic
import Theorems.hex_68.hex_90.Thm_P2M_HumanVerification_CauchyCrofton_inner_vtx_gt_of_between__b30ee5e68a2c

section
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
private theorem no_two_upcrossings (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {n : Point2} {s : ℝ} (hs : 0 < s) {j k : ℤ} (hjk : j < k) (hkm : k < j + A.m)
    (hj : (inner ℝ (vtx K A j) n : ℝ) ≤ s) (hj' : s < (inner ℝ (vtx K A (j + 1)) n : ℝ))
    (hk : (inner ℝ (vtx K A k) n : ℝ) ≤ s) (hk' : s < (inner ℝ (vtx K A (k + 1)) n : ℝ)) :
    False := by
  have hjk1 : j + 1 < k := by
    rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with h | h
    · rw [← h] at hk; linarith
    · exact h
  by_cases hspread : A.θ (k + 1) - A.θ (j + 1) ≤ Real.pi
  · have hmid := inner_vtx_gt_of_between' h0 hs (j := j + 1) (i := k) (k := k + 1)
      hjk1 (by omega) hspread hj' hk'.le
    linarith
  · push Not at hspread
    have hk1m : k + 1 < j + A.m := by
      rcases eq_or_lt_of_le (show k + 1 ≤ j + A.m by omega) with h | h
      · exfalso
        have hv : vtx K A (k + 1) = vtx K A j := by rw [h]; exact vtx_periodic j
        rw [hv] at hk'
        linarith
      · exact h
    have hshort : A.θ (j + 1 + A.m) - A.θ (k + 1) ≤ Real.pi := by
      have hp := A.period (j + 1)
      linarith
    have hend : s ≤ (inner ℝ (vtx K A (j + 1 + A.m)) n : ℝ) := by
      rw [vtx_periodic (j + 1)]; linarith
    have hmid := inner_vtx_gt_of_between' h0 hs (j := k + 1) (i := j + A.m) (k := j + 1 + A.m)
      hk1m (by omega) hshort hk' hend
    rw [vtx_periodic j] at hmid
    linarith
private theorem no_two_downcrossings (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {n : Point2} {s : ℝ} (hs : 0 < s) {j k : ℤ} (hjk : j < k) (hkm : k < j + A.m)
    (hj : s ≤ (inner ℝ (vtx K A j) n : ℝ)) (hj' : (inner ℝ (vtx K A (j + 1)) n : ℝ) < s)
    (hk : s ≤ (inner ℝ (vtx K A k) n : ℝ)) (hk' : (inner ℝ (vtx K A (k + 1)) n : ℝ) < s) :
    False := by
  have hjk1 : j + 1 < k := by
    rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with h | h
    · rw [← h] at hk; linarith
    · exact h
  by_cases hspread : A.θ k - A.θ j ≤ Real.pi
  · have hmid := inner_vtx_ge_of_between h0 hs (j := j) (i := j + 1) (k := k)
      (by omega) hjk1 hspread hj hk
    linarith
  · push Not at hspread
    have hshort : A.θ (j + A.m) - A.θ k ≤ Real.pi := by
      have hp := A.period j
      linarith
    rcases eq_or_lt_of_le (show k + 1 ≤ j + A.m by omega) with h | h
    · have hv : vtx K A (k + 1) = vtx K A j := by rw [h]; exact vtx_periodic j
      rw [hv] at hk'
      linarith
    · have hend : s ≤ (inner ℝ (vtx K A (j + A.m)) n : ℝ) := by
        rw [vtx_periodic j]; exact hj
      have hmid := inner_vtx_ge_of_between h0 hs (j := k) (i := k + 1) (k := j + A.m)
        (by omega) h hshort hk hend
      linarith
end HumanVerification.CauchyCrofton
end
end

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {u : Point2} {t : ℝ} (ht : t ≠ 0) {j k : ℤ}
    (hj : (inner ℝ (vtx K A j) u : ℝ) ≤ t) (hj' : t < (inner ℝ (vtx K A (j + 1)) u : ℝ))
    (hk : (inner ℝ (vtx K A k) u : ℝ) ≤ t) (hk' : t < (inner ℝ (vtx K A (k + 1)) u : ℝ)) :
    ∃ q : ℤ, k = j + q * A.m := by
  have hmZ : (0 : ℤ) < A.m := by exact_mod_cast A.m_pos
  rcases eq_or_ne ((k - j) % A.m) 0 with hr | hr
  · exact ⟨(k - j) / A.m, by
      have := Int.emod_add_ediv_mul (k - j) (A.m : ℤ)
      omega⟩
  exfalso
  set k' : ℤ := j + (k - j) % A.m with hk'def
  have hrnn : 0 ≤ (k - j) % A.m := Int.emod_nonneg _ (by omega)
  have hrlt : (k - j) % A.m < A.m := Int.emod_lt_of_pos _ hmZ
  have hjk' : j < k' := by omega
  have hk'm : k' < j + A.m := by omega
  have hvk : vtx K A k' = vtx K A k := by
    have hsplit : k = k' + ((k - j) / A.m) * A.m := by
      have := Int.emod_add_ediv_mul (k - j) (A.m : ℤ)
      omega
    conv_rhs => rw [hsplit]
    exact (vtx_periodic_zsmul _ _).symm
  have hvk1 : vtx K A (k' + 1) = vtx K A (k + 1) := by
    have hsplit : k + 1 = (k' + 1) + ((k - j) / A.m) * A.m := by
      have := Int.emod_add_ediv_mul (k - j) (A.m : ℤ)
      omega
    conv_rhs => rw [hsplit]
    exact (vtx_periodic_zsmul _ _).symm
  rw [← hvk] at hk
  rw [← hvk1] at hk'
  rcases lt_trichotomy t 0 with htneg | htzero | htpos
  · refine no_two_downcrossings h0 (n := -u) (s := -t) (by linarith) hjk' hk'm ?_ ?_ ?_ ?_
    · rw [inner_neg_right]; linarith
    · rw [inner_neg_right]; linarith
    · rw [inner_neg_right]; linarith
    · rw [inner_neg_right]; linarith
  · exact ht htzero
  · exact no_two_upcrossings h0 (n := u) (s := t) htpos hjk' hk'm hj hj' hk hk'
end HumanVerification.CauchyCrofton
