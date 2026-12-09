-- Prove2me | Definitions.hex_9f.hex_bf.Def_RNotes_P2M_PartI_equation_10_3_2_aux
-- name    : RNotes_P2M_PartI_equation_10_3_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:46:49.278008+00:00
-- url     : https://prove2.me/theorems/9fbf6418-d536-5822-82ce-9a56b82ecb22
-- title:
--   Lost Notebook formalization support module P2M.PartI.equation_10_3_2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.equation_10_3_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.equation_10_3_2_aux of the rnote repository at 91815bf1.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

/-- Tannery's theorem applied to the Lambert series
`∑_{m≥1} q^{a m} / (m (1 - q^{5m}))`, for `1 ≤ a ≤ 5`: as `q → 1⁻` the sum,
multiplied by `1-q`, tends to `π²/30`. -/
theorem p1032_tannery_lambert (a : ℕ) (ha : 1 ≤ a) (ha5 : a ≤ 5) :
    Tendsto (fun q : ℝ => (1 - q) * ∑' m : ℕ,
      q ^ (a * (m + 1)) / ((m : ℝ) + 1) / (1 - (q ^ 5) ^ (m + 1)))
      (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (Real.pi ^ 2 / 30)) := by
  let f : ℝ → ℕ → ℝ := fun q k =>
    (1 - q) * (q ^ (a * (k + 1)) / ((k : ℝ) + 1) / (1 - (q ^ 5) ^ (k + 1)))
  let g : ℕ → ℝ := fun k => 1 / (5 * ((k : ℝ) + 1) ^ 2)
  let bound : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) ^ 2
  have hzeta : HasSum bound (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).mpr
      hasSum_zeta_two
    simpa [bound, Finset.sum_range_one, Nat.cast_add, Nat.cast_one] using h
  have h_sum : Summable bound := hzeta.summable
  have hab : ∀ k : ℕ, Tendsto (f · k) (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (g k)) := by
    intro k
    let S : ℝ → ℝ := fun q => ∑ j ∈ Finset.range (5 * (k + 1)), q ^ j
    let G : ℝ → ℝ := fun q => (1 / S q) * (q ^ (a * (k + 1)) / (k + 1))
    have hScont : ContinuousAt S 1 := by
      dsimp [S]
      fun_prop
    have hSval : S 1 = 5 * (k + 1) := by
      simp [S]
    have hSne : S 1 ≠ 0 := by
      rw [hSval]
      positivity
    have hGcont : ContinuousAt G 1 := by
      dsimp [G]
      apply ContinuousAt.mul
      · exact ContinuousAt.div continuousAt_const hScont hSne
      · apply ContinuousAt.div_const
        fun_prop
    have hGval : G 1 = g k := by
      dsimp [G, g]
      rw [hSval]
      simp
      field_simp
    have hG : Tendsto G (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (g k)) := by
      rw [← hGval]
      exact hGcont.tendsto.mono_left nhdsWithin_le_nhds
    have heq : G =ᶠ[nhdsWithin (1 : ℝ) (Set.Ioo 0 1)] (f · k) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq0 : 0 < q := hq.1
      have hq1 : q < 1 := hq.2
      have hqne : q ≠ 1 := ne_of_lt hq1
      have hSpos : 0 < S q := by
        have hmem : 0 ∈ Finset.range (5 * (k + 1)) := by
          simp
        have hle : q ^ 0 ≤ S q := by
          dsimp [S]
          exact Finset.single_le_sum (fun j hj => (pow_pos hq0 j).le) hmem
        rw [pow_zero] at hle
        linarith
      have hgeom : 1 - (q ^ 5) ^ (k + 1) = (1 - q) * S q := by
        rw [← pow_mul]
        exact (mul_neg_geom_sum q (5 * (k + 1))).symm
      have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqne)
      dsimp [G, f]
      rw [hgeom]
      field_simp [hSpos.ne', h1q] <;> ring
    exact hG.congr' heq
  have h_bound : ∀ᶠ q in nhdsWithin (1 : ℝ) (Set.Ioo 0 1), ∀ k : ℕ, ‖f q k‖ ≤ bound k := by
    filter_upwards [self_mem_nhdsWithin] with q hq k
    have hq0 : 0 < q := hq.1
    have hq1 : q < 1 := hq.2
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ j ∈ Finset.range (5 * (k + 1)), q ^ j := ⟨_, rfl⟩
    have hgeom : 1 - (q ^ 5) ^ (k + 1) = (1 - q) * S := by
      rw [hSdef, ← pow_mul, mul_neg_geom_sum]
    have hlow : ((k : ℝ) + 1) * q ^ (a * (k + 1)) ≤ S := by
      calc ((k : ℝ) + 1) * q ^ (a * (k + 1))
          = ∑ j ∈ Finset.range (k + 1), q ^ (a * (k + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ ∑ j ∈ Finset.range (k + 1), q ^ j := by
            apply Finset.sum_le_sum
            intro j hj
            have hj' := Finset.mem_range.mp hj
            exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
        _ ≤ S := by
            rw [hSdef]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.mpr (by omega))
              (fun j _ _ => (pow_pos hq0 j).le)
    have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hlow
    have hfq : f q k = q ^ (a * (k + 1)) / (((k : ℝ) + 1) * S) := by
      show (1 - q) * (q ^ (a * (k + 1)) / ((k : ℝ) + 1) / (1 - (q ^ 5) ^ (k + 1))) = _
      rw [hgeom]
      field_simp [h1q.ne', hSpos.ne', hk.ne'] <;> ring
    rw [hfq, Real.norm_of_nonneg (by positivity)]
    show q ^ (a * (k + 1)) / (((k : ℝ) + 1) * S) ≤ 1 / ((k : ℝ) + 1) ^ 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hlow hk.le
    nlinarith [this]
  have ht := tendsto_tsum_of_dominated_convergence h_sum hab h_bound
  have hgsum : (∑' k : ℕ, g k) = Real.pi ^ 2 / 30 := by
    have h := hzeta.div_const 5
    have hg : (fun k => bound k / 5) = g := by
      funext k
      simp only [bound, g]
      field_simp <;> ring
    rw [hg] at h
    rw [h.tsum_eq]
    ring
  rw [hgsum] at ht
  have heq : (fun q : ℝ => ∑' k : ℕ, f q k) =ᶠ[nhdsWithin (1 : ℝ) (Set.Ioo 0 1)]
      (fun q : ℝ => (1 - q) * ∑' k : ℕ,
        q ^ (a * (k + 1)) / ((k : ℝ) + 1) / (1 - (q ^ 5) ^ (k + 1))) := by
    filter_upwards with q
    exact tsum_mul_left
  exact ht.congr' heq

end RamanujanLostNotebook.PartI


