-- Prove2me | solution 1 for ChoresWMMS.fractional_four_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:32:02.355793+00:00
-- url     : https://prove2.me/submissions/50041bec-e052-4581-9448-0ce0f27e3e96

import Theorems.hex_ad.hex_c5.Thm_ChoresWMMS_packing_dual_inequality
import Theorems.hex_8c.hex_d9.Thm_ChoresWMMS_fractional_assignment_duality

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) :
    ∃ x : N → M → ℝ, (∀ i e, 0 ≤ x i e) ∧ (∀ e, ∑ i, x i e = 1) ∧
      (∀ i e, 0 < x i e → I.v i e ≤ 2 * WMMS I i) ∧
      ∀ i, ∑ e, I.v i e * x i e ≤ 4 * WMMS I i := by
  classical
  obtain ⟨hpos, hnn⟩ := hI
  -- basic facts about WMMS
  have hU0 : ∀ i (A : M → N), 0 ≤ unfairness I i A := by
    intro i A; unfold unfairness
    obtain ⟨j⟩ := (inferInstance : Nonempty N)
    exact le_trans (div_nonneg (Finset.sum_nonneg (fun e _ => hnn i e)) (hpos j).le)
      (Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j))
  have hopt : ∀ i, ∃ B : M → N, WMMS I i = I.w i * unfairness I i B := by
    intro i
    obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
      (fun A => unfairness I i A)
    exact ⟨B, by unfold WMMS; rw [hB]⟩
  have hW0 : ∀ i, 0 ≤ WMMS I i := by
    intro i; obtain ⟨B, hB⟩ := hopt i; rw [hB]; exact mul_nonneg (hpos i).le (hU0 i B)
  -- items cost at most the bundle; bundles bounded by the optimal ratio
  have hbund : ∀ i (B : M → N) j, WMMS I i = I.w i * unfairness I i B →
      I.w i * I.cost i (bundle B j) ≤ WMMS I i * I.w j := by
    intro i B j hB
    have h := Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (mem_univ j)
    rw [div_le_iff₀ (hpos j)] at h
    rw [hB]
    calc I.w i * I.cost i (bundle B j) ≤ I.w i * (unfairness I i B * I.w j) :=
          mul_le_mul_of_nonneg_left h (hpos i).le
      _ = I.w i * unfairness I i B * I.w j := by ring
  have hzero : ∀ i, WMMS I i = 0 → ∀ e, I.v i e = 0 := by
    intro i hi e
    obtain ⟨B, hB⟩ := hopt i
    have h1 := hbund i B (B e) hB
    rw [hi, zero_mul] at h1
    have h2 : I.v i e ≤ I.cost i (bundle B (B e)) := by
      unfold Instance.cost
      exact Finset.single_le_sum (fun x _ => hnn i x) (by simp [bundle])
    have h3 : I.cost i (bundle B (B e)) ≤ 0 := by
      by_contra hc; rw [not_le] at hc; nlinarith [hpos i]
    exact le_antisymm (by linarith) (hnn i e)
  -- normalized costs
  set c : N → M → ℝ := fun i e => if WMMS I i = 0 then 0 else I.w i * I.v i e / WMMS I i with hcdef
  have hc : ∀ i e, 0 ≤ c i e := by
    intro i e; simp only [hcdef]; split_ifs
    · exact le_refl _
    · exact div_nonneg (mul_nonneg (hpos i).le (hnn i e)) (hW0 i)
  have hcsum : ∀ i (S : Finset M), WMMS I i ≠ 0 →
      ∑ e ∈ S, c i e = I.w i * I.cost i S / WMMS I i := by
    intro i S hi
    simp only [hcdef, if_neg hi, Instance.cost, Finset.mul_sum, Finset.sum_div]
  have hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ e ∈ univ.filter (fun e => B e = j), c i e ≤ I.w j := by
    intro i
    obtain ⟨B, hB⟩ := hopt i
    refine ⟨B, fun j => ?_⟩
    by_cases hi : WMMS I i = 0
    · simp only [hcdef, if_pos hi, Finset.sum_const_zero]; exact (hpos j).le
    · have hWp : 0 < WMMS I i := lt_of_le_of_ne (hW0 i) (Ne.symm hi)
      have := hcsum i (bundle B j) hi
      simp only [bundle] at this
      rw [this, div_le_iff₀ hWp]
      have := hbund i B j hB
      simp only [bundle] at this
      linarith
  -- eligibility: c i e ≤ 2 w_i
  obtain ⟨hmax, -, hmaxeq⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := N)) I.w
  have hel : ∀ e, ∃ i, c i e ≤ 2 * I.w i := by
    intro e
    refine ⟨hmax, ?_⟩
    obtain ⟨B, hB⟩ := hpack hmax
    have h1 : c hmax e ≤ ∑ e' ∈ univ.filter (fun e' => B e' = B e), c hmax e' :=
      Finset.single_le_sum (fun x _ => hc hmax x) (by simp)
    have h2 : I.w (B e) ≤ I.w hmax := by
      rw [← hmaxeq]; exact Finset.le_sup' I.w (mem_univ _)
    linarith [hB (B e), hpos hmax]
  -- dual inequality and duality
  have hdual : ∀ lam : N → ℝ, (∀ i, 0 ≤ lam i) → ∀ p : M → ℝ, (∀ h, 0 ≤ p h) →
      (∀ i h, c i h ≤ 2 * I.w i → p h ≤ lam i * c i h) → ∑ h, p h ≤ 4 * ∑ i, lam i * I.w i :=
    fun lam hlam p hp hd => packing_dual_inequality I.w hpos c hc hpack lam hlam p hp hd
  obtain ⟨x, hx0, hxel, hx1, hxl⟩ :=
    fractional_assignment_duality I.w c (fun i h => c i h ≤ 2 * I.w i) hel 4 hdual hc
  refine ⟨x, hx0, hx1, fun i e hxe => ?_, fun i => ?_⟩
  · have hce : c i e ≤ 2 * I.w i := by
      by_contra hne; exact (ne_of_gt hxe) (hxel i e hne)
    by_cases hi : WMMS I i = 0
    · rw [hzero i hi e, hi]; norm_num
    · have hWp : 0 < WMMS I i := lt_of_le_of_ne (hW0 i) (Ne.symm hi)
      simp only [hcdef, if_neg hi] at hce
      rw [div_le_iff₀ hWp] at hce
      nlinarith [hpos i]
  · by_cases hi : WMMS I i = 0
    · simp [hzero i hi, hi]
    · have hWp : 0 < WMMS I i := lt_of_le_of_ne (hW0 i) (Ne.symm hi)
      have h := hxl i
      have hrw : ∑ h, c i h * x i h = I.w i / WMMS I i * ∑ e, I.v i e * x i e := by
        simp only [hcdef, if_neg hi, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; ring
      rw [hrw] at h
      have hk : 0 < I.w i / WMMS I i := div_pos (hpos i) hWp
      have : ∑ e, I.v i e * x i e ≤ 4 * I.w i / (I.w i / WMMS I i) := by
        rw [le_div_iff₀ hk]; linarith
      calc ∑ e, I.v i e * x i e ≤ 4 * I.w i / (I.w i / WMMS I i) := this
        _ = 4 * WMMS I i := by have := hpos i; field_simp
