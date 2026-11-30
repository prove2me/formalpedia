-- Prove2me | solution 1 for WeightedMajority.Shifting.Supplement.theorem_7_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:06.131274+00:00
-- url     : https://prove2.me/submissions/e6824fbb-158c-4ea2-b4a8-dd59b54963d2

import Definitions.hex_19.hex_e8.Def_WeightedMajority_Basic_IsWMRun

open WeightedMajority

theorem solution {X : Type*} {n T : ℕ} (φ : Fin n → X → Bool) (M : Fin n → ℕ)
    (instances : Fin T → X) (label prediction : Fin T → Bool) (w : ℕ → Fin n → ℝ)
    (hsum : ∑ i : Fin n, (1 / (2 : ℝ) ^ M i) < 2)
    (hrun : WeightedMajority.Basic.IsWMRun 0 (fun i => 1 / (2 : ℝ) ^ M i)
      (fun t i => φ i (instances t)) label w prediction)
    (i : Fin n) (hconsistent : ∀ t, label t = φ i (instances t)) :
    WeightedMajority.Basic.mistakeCount prediction label ≤ M i := by
      classical
      let mis : ℕ → ℕ := fun t => if h : t < T then
        (if prediction ⟨t, h⟩ ≠ label ⟨t, h⟩ then 1 else 0) else 0
      let m : ℕ → ℕ := fun t => ∑ k ∈ Finset.range t, mis k
      let W : ℕ → ℝ := fun t => ∑ j : Fin n, w t j
      have hupd : ∀ (s : Fin T) j, w (s.val + 1) j =
          if prediction s ≠ label s ∧ φ j (instances s) ≠ label s then 0 else w s.val j := by
        intro s j
        rw [hrun.update s j]
        split_ifs <;> simp
      have key : ∀ t, t ≤ T → (∀ j, 0 ≤ w t j) ∧ w t i = w 0 i ∧ (2 : ℝ) ^ (m t) * W t ≤ W 0 := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨fun j => ?_, rfl, by simp [m]⟩
          rw [hrun.initial_weight j]
          exact le_of_lt (hrun.initial_pos j)
        | succ t ih =>
          intro ht
          have htT : t < T := ht
          obtain ⟨hnn, hi, hpot⟩ := ih (le_of_lt htT)
          set s : Fin T := ⟨t, htT⟩ with hs
          have hupd' : ∀ j, w (t + 1) j =
              if prediction s ≠ label s ∧ φ j (instances s) ≠ label s then 0 else w t j :=
            fun j => hupd s j
          have hnn' : ∀ j, 0 ≤ w (t + 1) j := by
            intro j; rw [hupd' j]; split_ifs
            · exact le_refl _
            · exact hnn j
          have hi' : w (t + 1) i = w 0 i := by
            rw [hupd' i, if_neg, hi]
            rintro ⟨_, h2⟩
            exact h2 (hconsistent s).symm
          have hm : m (t + 1) = m t + mis t := Finset.sum_range_succ _ _
          refine ⟨hnn', hi', ?_⟩
          by_cases hmis : prediction s ≠ label s
          · have hmt : mis t = 1 := by
              simp only [mis, dif_pos htT]
              rw [if_pos hmis]
            have hW1 : W (t + 1) = ∑ j : Fin n, if φ j (instances s) = label s then w t j else 0 := by
              simp only [W]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [hupd' j]
              by_cases hj : φ j (instances s) = label s
              · simp [hj]
              · simp [hj, hmis]
            have hW0 : W t = (∑ j : Fin n, if φ j (instances s) = label s then w t j else 0)
                + (∑ j : Fin n, if φ j (instances s) = !label s then w t j else 0) := by
              simp only [W]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              cases h1 : φ j (instances s) <;> cases h2 : label s <;> simp
            have hvote : (∑ j : Fin n, if φ j (instances s) = label s then w t j else 0)
                ≤ (∑ j : Fin n, if φ j (instances s) = !label s then w t j else 0) := by
              have h0 := hrun.predict_zero s
              have h1 := hrun.predict_one s
              simp only [WeightedMajority.Basic.voteWeight] at h0 h1
              cases hl : label s <;> cases hp : prediction s <;> rw [hl, hp] at hmis <;>
                simp at hmis
              · simp only [Bool.not_false]
                by_contra hc
                rw [not_le] at hc
                have := h0 hc
                rw [hp] at this
                exact absurd this (by simp)
              · simp only [Bool.not_true]
                by_contra hc
                rw [not_le] at hc
                have := h1 hc
                rw [hp] at this
                exact absurd this (by simp)
            rw [hm, hmt, pow_succ]
            have hpos : (0 : ℝ) ≤ 2 ^ m t := by positivity
            calc (2 : ℝ) ^ m t * 2 * W (t + 1) = 2 ^ m t * (2 * W (t + 1)) := by ring
              _ ≤ 2 ^ m t * W t := by
                apply mul_le_mul_of_nonneg_left _ hpos
                rw [hW1, hW0]; linarith
              _ ≤ W 0 := hpot
          · have hmt : mis t = 0 := by
              simp only [mis, dif_pos htT]
              rw [if_neg hmis]
            have hW1 : W (t + 1) = W t := by
              simp only [W]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [hupd' j, if_neg (fun h => hmis h.1)]
            rw [hm, hmt, add_zero, hW1]
            exact hpot
      obtain ⟨hnn, hi, hpot⟩ := key T le_rfl
      have hmc : WeightedMajority.Basic.mistakeCount prediction label = m T := by
        simp only [WeightedMajority.Basic.mistakeCount, m, mis]
        rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        simp [s.isLt]
      have hW0 : W 0 < 2 := by
        simp only [W]
        calc ∑ j : Fin n, w 0 j = ∑ j : Fin n, (1 / (2 : ℝ) ^ M j) :=
              Finset.sum_congr rfl (fun j _ => hrun.initial_weight j)
          _ < 2 := hsum
      have hWi : w T i ≤ W T := by
        simp only [W]
        exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      have hwi : w T i = 1 / (2 : ℝ) ^ M i := by rw [hi, hrun.initial_weight i]
      rw [hmc]
      have hlt : (2 : ℝ) ^ m T * (1 / (2 : ℝ) ^ M i) < 2 := by
        calc (2 : ℝ) ^ m T * (1 / (2 : ℝ) ^ M i) = 2 ^ m T * w T i := by rw [hwi]
          _ ≤ 2 ^ m T * W T := mul_le_mul_of_nonneg_left hWi (by positivity)
          _ ≤ W 0 := hpot
          _ < 2 := hW0
      have hlt2 : (2 : ℝ) ^ m T < 2 ^ (M i + 1) := by
        have hp : (0 : ℝ) < 2 ^ M i := by positivity
        rw [pow_succ]
        rw [mul_one_div, div_lt_iff₀ hp] at hlt
        linarith
      have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt2
      omega
