-- Prove2me | solution 1 for GMCPBandit.Regret.whole_curvature_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:22:38.465604+00:00
-- url     : https://prove2.me/submissions/a65a0120-884e-42d4-b2d4-893b86a4236d

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory

namespace GMCPBandit.Regret

private lemma wc_l1_split {d : ℕ} (S : Finset (Fin d)) (u : Fin d → ℝ) :
    l1 u = l1 (restrictTo S u) + l1 (restrictTo Sᶜ u) := by
  classical
  unfold l1 restrictTo
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · have : i ∉ Sᶜ := by simpa using hi
    simp [hi]
  · have : i ∈ Sᶜ := by simpa using hi
    simp [hi]

private lemma wc_dot_le {d : ℕ} (x ξ : Fin d → ℝ) (c : ℝ) (hx : ∀ i, |x i| ≤ c) :
    |x ⬝ᵥ ξ| ≤ c * l1 ξ := by
  unfold dotProduct l1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (A W Bad : Finset ℕ) (hWA : W ⊆ A) (hWne : W.Nonempty)
    (x : ℕ → Fin d → ℝ) (U : Set (Fin d → ℝ)) (c : ℕ → ℝ) (σ2 xmax : ℝ) (hxmax : 0 ≤ xmax)
    (hc0 : ∀ s ∈ A, 0 ≤ c s) (hcσ : ∀ s ∈ A, c s ≤ σ2) (hx : ∀ s ∈ A, ∀ i, |x s i| ≤ xmax)
    (hBad : ∀ s ∈ A, x s ∈ U → s ∉ W → s ∈ Bad) (S : Finset (Fin d)) (κ1 ε : ℝ)
    (hBadc : (Bad.card : ℝ) ≤ ε * A.card) (u : Fin d → ℝ)
    (hu : l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u))
    (hall : κ1 * l1 (restrictTo S u) ^ 2 * A.card ≤
      ∑ s ∈ A, U.indicator (fun _ => (1 : ℝ)) (x s) * c s * (x s ⬝ᵥ u) ^ 2)
    (hpos : 16 * σ2 * xmax ^ 2 * ε ≤ κ1) :
    (κ1 - 16 * σ2 * xmax ^ 2 * ε) * l1 (restrictTo S u) ^ 2 ≤
      (∑ s ∈ W, c s * (x s ⬝ᵥ u) ^ 2) / W.card := by
  classical
  set q : ℕ → ℝ := fun s => c s * (x s ⬝ᵥ u) ^ 2 with hq
  set L := l1 (restrictTo S u) with hL
  set B := 16 * σ2 * xmax ^ 2 * L ^ 2 with hB
  have hq0 : ∀ s ∈ A, 0 ≤ q s := fun s hs => mul_nonneg (hc0 s hs) (sq_nonneg _)
  have hl1 : l1 u ≤ 4 * L := by rw [wc_l1_split S u]; linarith
  have hqb : ∀ s ∈ A, q s ≤ B := by
    intro s hs
    have hdot : |x s ⬝ᵥ u| ≤ xmax * (4 * L) :=
      (wc_dot_le (x s) u xmax (hx s hs)).trans (mul_le_mul_of_nonneg_left hl1 hxmax)
    have hsq : (x s ⬝ᵥ u) ^ 2 ≤ (xmax * (4 * L)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdot 2
    have hσ0 : 0 ≤ σ2 := (hc0 s hs).trans (hcσ s hs)
    calc q s = c s * (x s ⬝ᵥ u) ^ 2 := rfl
      _ ≤ σ2 * (xmax * (4 * L)) ^ 2 :=
          mul_le_mul (hcσ s hs) hsq (sq_nonneg _) hσ0
      _ = B := by rw [hB]; ring
  set F := A.filter (fun s => x s ∈ U) with hF
  have hind : ∑ s ∈ A, U.indicator (fun _ => (1 : ℝ)) (x s) * c s * (x s ⬝ᵥ u) ^ 2 =
      ∑ s ∈ F, q s := by
    rw [hF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : x s ∈ U
    · simp [h, hq]
    · simp [h]
  have hsplit : ∑ s ∈ F, q s = ∑ s ∈ F.filter (fun s => s ∈ W), q s +
      ∑ s ∈ F.filter (fun s => s ∉ W), q s := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hFA : F ⊆ A := Finset.filter_subset _ _
  have h1 : ∑ s ∈ F.filter (fun s => s ∈ W), q s ≤ ∑ s ∈ W, q s := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => (Finset.mem_filter.mp hs).2) ?_
    intro s hs _; exact hq0 s (hWA hs)
  have h2 : ∑ s ∈ F.filter (fun s => s ∉ W), q s ≤ ∑ s ∈ Bad ∩ A, q s := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) ?_
    · obtain ⟨hsF, hsW⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsA, hsU⟩ := Finset.mem_filter.mp hsF
      exact Finset.mem_inter.mpr ⟨hBad s hsA hsU hsW, hsA⟩
    · intro s hs _; exact hq0 s (Finset.mem_inter.mp hs).2
  have h3 : ∑ s ∈ Bad ∩ A, q s ≤ ((Bad ∩ A).card : ℝ) * B := by
    have := Finset.sum_le_sum (s := Bad ∩ A) (g := fun _ => B)
      (fun s (hs : s ∈ Bad ∩ A) => hqb s (Finset.mem_inter.mp hs).2)
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  have hB0 : 0 ≤ B := by
    obtain ⟨s, hs⟩ := hWne
    exact (hq0 s (hWA hs)).trans (hqb s (hWA hs))
  have h4 : ((Bad ∩ A).card : ℝ) * B ≤ ε * A.card * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB0
    have hc : ((Bad ∩ A).card : ℝ) ≤ Bad.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    exact hc.trans hBadc
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast Finset.card_pos.mpr hWne
  have hWA' : (W.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hWA
  have hmain : (κ1 - 16 * σ2 * xmax ^ 2 * ε) * L ^ 2 * A.card ≤ ∑ s ∈ W, q s := by
    have e : (κ1 - 16 * σ2 * xmax ^ 2 * ε) * L ^ 2 * A.card =
        κ1 * L ^ 2 * A.card - ε * A.card * B := by rw [hB]; ring
    rw [e]
    linarith
  have hnn : 0 ≤ (κ1 - 16 * σ2 * xmax ^ 2 * ε) * L ^ 2 := by
    have : 0 ≤ κ1 - 16 * σ2 * xmax ^ 2 * ε := by linarith
    positivity
  rw [le_div_iff₀ hWpos]
  calc (κ1 - 16 * σ2 * xmax ^ 2 * ε) * L ^ 2 * W.card
      ≤ (κ1 - 16 * σ2 * xmax ^ 2 * ε) * L ^ 2 * A.card := mul_le_mul_of_nonneg_left hWA' hnn
    _ ≤ ∑ s ∈ W, q s := hmain

