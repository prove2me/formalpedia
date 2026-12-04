-- Prove2me | solution 1 for CoverModular.dual_feasible_alphaBar_betaBar
-- status  : ACCEPTED   (prove)
-- author  : @ywei
-- created : 2026-12-03T19:08:29.999814+00:00
-- url     : https://prove2.me/submissions/62611963-c9f2-49bb-97c9-31151020464e

import Definitions.hex_69.hex_61.Def_CoverModular_IsOptimal
import Definitions.hex_cc.hex_94.Def_CoverModular_IsDualFeasible
import Definitions.hex_7d.hex_9a.Def_CoverModular_alphaBar

open BipartiteMatchingHT.Delay CoverModular

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem scaled_sum_le {K : Type} [Fintype K] (u : ℝ) (s z : K → ℝ)
    (hu : 0 ≤ u) (hs : ∀ k, s k ≤ 1) (hz : ∀ k, 0 ≤ z k) :
    (∑ k, u * s k * z k) ≤ u * ∑ k, z k := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right (hs k) (hz k)) hu

private theorem fraction_capacity {C D : ℝ} (hC : 0 < C) :
    (1 - min C D / C) * C + min C D = C := by
  have he := div_mul_cancel₀ (min C D) (ne_of_gt hC)
  linarith only [he]

theorem solution (c : I → ℝ) (d : J → ℝ) (p : I → J → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ j, 0 ≤ d j) (hp : ∀ i j, 0 ≤ p i j)
    (P : ℝ) (hP0 : 0 ≤ P) (hP : ∀ i j, p i j ≤ P)
    (S : Finset (I × J)) (x : I → J → ℝ) (hx : IsOptimal c d p S x) :
    IsDualFeasible p S (alphaBar c p P x) (betaBar d p P x) := by
  obtain ⟨⟨hx0, hxOff, hxC, hxD⟩, hopt⟩ := hx
  have ha (i : I) : 0 ≤ alphaBar c p P x i := by
    by_cases hi : 0 < c i
    · rw [alphaBar, if_pos hi]
      exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hp i j) (hx0 i j)) (hc i)
    · simpa [alphaBar, hi] using hP0
  have hb (j : J) : 0 ≤ betaBar d p P x j := by
    by_cases hj : 0 < d j
    · rw [betaBar, if_pos hj]
      exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hp i j) (hx0 i j)) (hd j)
    · simpa [betaBar, hj] using hP0
  refine ⟨?_, ha, hb⟩
  intro i j hij
  by_cases hci : 0 < c i
  · by_cases hdj : 0 < d j
    · let t := min (c i) (d j)
      have ht : 0 < t := lt_min hci hdj
      let r (k : I) := if k = i then t / c i else 0
      let s (l : J) := if l = j then t / d j else 0
      let trim (k : I) (l : J) := (1 - r k) * (1 - s l) * x k l
      let bump (k : I) (l : J) := if k = i then (if l = j then t else 0) else 0
      let y (k : I) (l : J) := trim k l + bump k l
      have hr (k : I) : 0 ≤ r k ∧ r k ≤ 1 := by
        by_cases h : k = i
        · have hle : t / c i ≤ 1 := (div_le_iff₀ hci).mpr (by simpa only [one_mul] using min_le_left (c i) (d j))
          simpa only [r, if_pos h] using And.intro (div_nonneg ht.le (hc i)) hle
        · simp [r, h]
      have hs (l : J) : 0 ≤ s l ∧ s l ≤ 1 := by
        by_cases h : l = j
        · have hle : t / d j ≤ 1 := (div_le_iff₀ hdj).mpr (by simpa only [one_mul] using min_le_right (c i) (d j))
          simpa only [s, if_pos h] using And.intro (div_nonneg ht.le (hd j)) hle
        · simp [s, h]
      have hbump (k : I) (l : J) : 0 ≤ bump k l := by
        by_cases h : k = i <;> by_cases h' : l = j <;> simp [bump, h, h', ht.le]
      have hy : (network c d S).Feasible y := by
        refine ⟨fun k l => ?_, fun k l h => ?_, fun k => ?_, fun l => ?_⟩
        · exact add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hr k).2)
            (sub_nonneg.mpr (hs l).2)) (hx0 k l)) (hbump k l)
        · change (k, l) ∉ S at h
          have hxz := hxOff k l h
          have hne : ¬ (k = i ∧ l = j) := by
            rintro ⟨rfl, rfl⟩
            exact h hij
          have hz : bump k l = 0 := by
            by_cases hk : k = i <;> by_cases hl : l = j <;> simp_all [bump]
          simp [y, trim, hxz, hz]
        · have hb : ∑ l, bump k l = if k = i then t else 0 := by by_cases h : k = i <;> simp [bump, h]
          have hcap : (1 - r k) * c k + (if k = i then t else 0) = c k := by
            by_cases h : k = i
            · subst k
              simpa [r, t] using fraction_capacity (D := d j) hci
            · simp [r, h]
          change (∑ l : J, (trim k l + bump k l)) ≤ c k
          rw [Finset.sum_add_distrib, hb, ← hcap]
          apply add_le_add_left _ _
          exact (scaled_sum_le (1 - r k) (fun l => 1 - s l) (x k)
            (sub_nonneg.mpr (hr k).2) (fun l => sub_le_self _ (hs l).1) (hx0 k)).trans
            (mul_le_mul_of_nonneg_left (hxC k) (sub_nonneg.mpr (hr k).2))
        · have hb : ∑ k, bump k l = if l = j then t else 0 := by by_cases h : l = j <;> simp [bump, h]
          have hcap : (1 - s l) * d l + (if l = j then t else 0) = d l := by
            by_cases h : l = j
            · subst l
              simpa [s, t, min_comm] using fraction_capacity (D := c i) hdj
            · simp [s, h]
          change (∑ k : I, (trim k l + bump k l)) ≤ d l
          rw [Finset.sum_add_distrib, hb, ← hcap]
          apply add_le_add_left _ _
          have htrim := scaled_sum_le (1 - s l) (fun k => 1 - r k) (fun k => x k l)
            (sub_nonneg.mpr (hs l).2) (fun k => sub_le_self _ (hr k).1) (fun k => hx0 k l)
          exact (by simpa only [trim, mul_comm (1 - s l)] using htrim :
            (∑ k, trim k l) ≤ (1 - s l) * ∑ k, x k l).trans
            (mul_le_mul_of_nonneg_left (hxD l) (sub_nonneg.mpr (hs l).2))
      have hrow : (∑ k, ∑ l, r k * (p k l * x k l)) = t * alphaBar c p P x i := by
        simp_rw [← Finset.mul_sum]
        simp [r, ite_mul, alphaBar, hci]
        ring
      have hcol : (∑ k, ∑ l, s l * (p k l * x k l)) = t * betaBar d p P x j := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        simp [s, ite_mul, betaBar, hdj]
        ring
      have hadded : (∑ k, ∑ l, p k l * bump k l) = t * p i j := by
        simp [bump, mul_ite, mul_comm]
      have hterm (k : I) (l : J) :
          p k l * x k l - r k * (p k l * x k l) - s l * (p k l * x k l) + p k l * bump k l ≤ p k l * y k l := by
        have hnon := mul_nonneg (mul_nonneg (hr k).1 (hs l).1) (mul_nonneg (hp k l) (hx0 k l))
        dsimp [y, trim]
        linarith only [hnon]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
        Finset.sum_le_sum (s := Finset.univ) fun l _ => hterm k l
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hrow, hcol, hadded] at hsum
      change profit p x - t * alphaBar c p P x i - t * betaBar d p P x j + t * p i j ≤ profit p y at hsum
      apply (mul_le_mul_iff_of_pos_left ht).mp
      linarith only [hsum, hopt y hy]
    · rw [betaBar, if_neg hdj]
      exact (hP i j).trans (le_add_of_nonneg_left (ha i))
  · rw [alphaBar, if_neg hci]
    exact (hP i j).trans (le_add_of_nonneg_right (hb j))
