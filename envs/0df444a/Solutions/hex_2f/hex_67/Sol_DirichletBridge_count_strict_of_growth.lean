-- Prove2me | solution 1 for DirichletBridge.count_strict_of_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:53:50.304872+00:00
-- url     : https://prove2.me/submissions/d529b8d3-ca7b-47a8-b5c4-5940a59adcd9

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_15.hex_78.Thm_DirichletBridge_countingSet_finite_of_growth

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
namespace DirichletBridge
theorem _root_.solution (eig : ℕ → ℝ) (hmono : Monotone eig)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hbound : ∀ j, 1 ≤ j → c * j < a * eig j) {E : ℝ} (hE : 0 < E) :
    c * count eig E < a * E := by
  classical
  have hfin := countingSet_finite_of_growth eig ha hc hbound E
  by_cases hne : (countingSet eig E).Nonempty
  · let s := hfin.toFinset
    have hs : s.Nonempty := by simpa [s] using hne
    let m := s.max' hs
    have hm : m ∈ countingSet eig E := by
      exact hfin.mem_toFinset.mp (Finset.max'_mem s hs)
    have hset : countingSet eig E = Set.Icc 1 m := by
      ext j
      constructor
      · intro hj
        exact ⟨hj.1, Finset.le_max' s j (hfin.mem_toFinset.mpr hj)⟩
      · intro hj
        exact ⟨hj.1, (hmono hj.2).trans hm.2⟩
    have hcount : count eig E = m := by
      simp [count, hset]
    rw [hcount]
    exact (hbound m hm.1).trans_le (mul_le_mul_of_nonneg_left hm.2 ha.le)
  · have hzero : count eig E = 0 := by
      simp [count, Set.not_nonempty_iff_eq_empty.mp hne]
    rw [hzero, Nat.cast_zero, mul_zero]
    exact mul_pos ha hE
end DirichletBridge
