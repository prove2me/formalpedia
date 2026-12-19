-- Prove2me | solution 1 for PrimeGap186.trial_geometric_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:46:11.753262+00:00
-- url     : https://prove2.me/submissions/d1cc943c-0aea-4ad7-a775-8255f7f863e2

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
theorem solution (k x : ℝ) (hk : 0 < k) (hx : k ≤ x) (hu : x ≤ 3*k) (n : ℕ) :
    let R := fun t : ℝ => (∑ i ∈ Finset.range n, (1-t/(2*k))^i) / (2*k)
    0 ≤ R x ∧ R x ≤ 2/k ∧ |1/x - R x| ≤ (1/2:ℝ)^n / k := by
  intro R
  let q := 1-x/(2*k)
  have hp := hk.trans_le hx
  have hb : |q| ≤ (1/2:ℝ) := by
    have a : x/(2*k) ≤ 3/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have b : 1/2 ≤ x/(2*k) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    unfold q
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he : |q^n| ≤ (1/2:ℝ)^n := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  have ho : |q^n| ≤ 1 := he.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have eid : R x = (1-q^n)/x := by
    change (∑ i ∈ Finset.range n, q^i) / (2*k) = _
    have g := geom_sum_mul q n
    have e : q-1 = -(x/(2*k)) := by unfold q;ring
    rw [e] at g
    field_simp at g ⊢
    linarith
  rw [eid]
  refine ⟨div_nonneg (by linarith [(abs_le.mp ho).2]) hp.le,?_,?_⟩
  · exact div_le_div₀ (by norm_num) (by linarith [(abs_le.mp ho).1]) hk hx
  · rw [← sub_div,sub_sub_cancel,abs_div,abs_of_pos hp]
    exact div_le_div₀ (by positivity) he hk hx
