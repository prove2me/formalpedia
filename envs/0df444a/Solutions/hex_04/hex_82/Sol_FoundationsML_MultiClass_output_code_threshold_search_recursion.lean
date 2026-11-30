-- Prove2me | solution 1 for FoundationsML.MultiClass.output_code_threshold_search_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:07.09887+00:00
-- url     : https://prove2.me/submissions/506b0c41-b550-442a-9a8b-9c6b97814a5d

import Mathlib

open Finset

theorem solution {k : ℕ} (hk : 1 ≤ k) (D : ℕ → ℝ)
    (hD : ∀ u v, 1 ≤ u → u ≤ v → v ≤ k → D v ≤ D u) :
    let F : ℝ → ℝ := fun θ => ∑ u ∈ Icc 1 k, min θ (D u)
    let Φ : ℕ → ℝ := fun r => 1 - (F (D 1) - F (D r))
    Φ 1 = 1 ∧
    -- Eq. (39)
    (∀ r, 1 ≤ r → r < k → Φ (r + 1) = Φ r - r * (D r - D (r + 1))) ∧
    -- Eq. (40): the stopping index gives the threshold
    (∀ r, 1 ≤ r → r ≤ k → 0 < Φ r → (r = k ∨ Φ (r + 1) ≤ 0) →
      F (D r - Φ r / r) = ∑ u ∈ Icc 1 k, D u - 1 ∧ D r - Φ r / r < D r ∧
        (r < k → D (r + 1) ≤ D r - Φ r / r)) ∧
    -- the search terminates
    (∃ r, 1 ≤ r ∧ r ≤ k ∧ 0 < Φ r ∧ (r = k ∨ Φ (r + 1) ≤ 0)) := by
  intro F Φ
  -- `F` is linear on `[D (r+1), D r]` with slope `r`
  have hlin : ∀ r, 1 ≤ r → r ≤ k → ∀ θ, (r < k → D (r + 1) ≤ θ) → θ ≤ D r →
      F θ = r * θ + ∑ u ∈ Ioc r k, D u := by
    intro r hr1 hrk θ hθ1 hθ2
    show ∑ u ∈ Icc 1 k, min θ (D u) = _
    rw [← sum_filter_add_sum_filter_not (Icc 1 k) (fun u => u ≤ r)]
    have e1 : (Icc 1 k).filter (fun u => u ≤ r) = Icc 1 r := by ext u; simp; omega
    have e2 : (Icc 1 k).filter (fun u => ¬ u ≤ r) = Ioc r k := by ext u; simp; omega
    rw [e1, e2]
    congr 1
    · rw [sum_congr rfl fun u hu => min_eq_left (hθ2.trans (by
        have := mem_Icc.1 hu; exact hD u r this.1 this.2 hrk))]
      simp
    · refine sum_congr rfl fun u hu => min_eq_right ?_
      have := mem_Ioc.1 hu
      exact (hD (r + 1) u (by omega) (by omega) this.2).trans (hθ1 (by omega))
  have hF1 : F (D 1) = ∑ u ∈ Icc 1 k, D u := by
    refine sum_congr rfl fun u hu => min_eq_right ?_
    have := mem_Icc.1 hu; exact hD 1 u le_rfl this.1 this.2
  have hFr : ∀ r, 1 ≤ r → r ≤ k → F (D r) = r * D r + ∑ u ∈ Ioc r k, D u := fun r h1 h2 =>
    hlin r h1 h2 (D r) (fun h => hD r (r + 1) h1 (by omega) h) le_rfl
  have hΦ : ∀ r, Φ r = 1 - (∑ u ∈ Icc 1 k, D u - F (D r)) := fun r => by simp only [Φ, hF1]
  refine ⟨by simp only [Φ]; ring, fun r h1 h2 => ?_, fun r h1 h2 hpos hstop => ?_, ?_⟩
  · rw [hΦ, hΦ, hFr r h1 h2.le, hFr (r + 1) (by omega) h2]
    have : Ioc r k = insert (r + 1) (Ioc (r + 1) k) := by ext u; simp; omega
    rw [this, sum_insert (by simp)]
    push_cast; ring
  · have hr : (0 : ℝ) < r := by exact_mod_cast h1
    have hlt : D r - Φ r / r < D r := by have := div_pos hpos hr; linarith
    have hge : r < k → D (r + 1) ≤ D r - Φ r / r := by
      intro hrk
      rcases hstop with h | h
      · omega
      have e := (show Φ (r + 1) = Φ r - r * (D r - D (r + 1)) by
        rw [hΦ, hΦ, hFr r h1 h2, hFr (r + 1) (by omega) hrk]
        have : Ioc r k = insert (r + 1) (Ioc (r + 1) k) := by ext u; simp; omega
        rw [this, sum_insert (by simp)]
        push_cast; ring)
      have : Φ r ≤ r * (D r - D (r + 1)) := by linarith
      have : Φ r / r ≤ D r - D (r + 1) := by rw [div_le_iff₀ hr]; linarith
      linarith
    refine ⟨?_, hlt, hge⟩
    rw [hlin r h1 h2 _ hge hlt.le]
    have := hΦ r
    rw [hFr r h1 h2] at this
    field_simp
    linarith
  · -- the largest index with `Φ r > 0`
    set S := (Icc 1 k).filter (fun r => 0 < Φ r)
    have h1S : 1 ∈ S := mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hk⟩, by simp only [Φ]; norm_num⟩
    have hSne : S.Nonempty := ⟨1, h1S⟩
    set r := S.max' hSne
    have hrS := mem_filter.1 (max'_mem S hSne)
    refine ⟨r, (mem_Icc.1 hrS.1).1, (mem_Icc.1 hrS.1).2, hrS.2, ?_⟩
    by_cases hrk : r = k
    · exact Or.inl hrk
    right
    by_contra hc
    push Not at hc
    have : r + 1 ∈ S := mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hrS.1).2; omega⟩, hc⟩
    have := le_max' S _ this
    omega
