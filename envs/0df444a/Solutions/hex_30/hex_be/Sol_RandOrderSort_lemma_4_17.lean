-- Prove2me | solution 1 for RandOrderSort.lemma_4_17
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:19:07.420269+00:00
-- url     : https://prove2.me/submissions/ad410796-ac31-4a3e-9d9d-0c809e4b5cc1

import Mathlib
import Definitions.hex_44.hex_6f.Def_RandOrderSort_OnlineCmpAlg

section
namespace RandOrderSort.Dev.L417
open RandOrderSort

lemma ordVal_mono {n : ℕ} (v : Fin n → ℝ) (r : Fin n ≃ Fin n)
    (hm : ∀ i j, r i < r j → v i ≤ v j) {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    ordVal v r a ≤ ordVal v r b := by
  have ha : a < n := lt_of_le_of_lt hab hb
  unfold ordVal
  rw [dif_pos ha, dif_pos hb]
  rcases hab.eq_or_lt with h | h
  · subst h; exact le_rfl
  · apply hm
    simp only [Equiv.apply_symm_apply]
    exact h

lemma v_eq {n : ℕ} (v : Fin n → ℝ) (r : Fin n ≃ Fin n) (i : Fin n) :
    v i = ordVal v r (r i).1 := by
  unfold ordVal
  rw [dif_pos (r i).2]
  simp

lemma opt_eq {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (r : Fin n ≃ Fin n)
    (hm : ∀ i j, r i < r j → v i ≤ v j) :
    OPT v = ordVal v r (n - 1) - ordVal v r 0 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsup : (⨆ i, v i) = ordVal v r (n - 1) := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      rw [v_eq v r i]
      exact ordVal_mono v r hm (by have := (r i).2; omega) (by omega)
    · have : ordVal v r (n - 1) = v (r.symm ⟨n - 1, by omega⟩) := by
        unfold ordVal; rw [dif_pos (by omega)]
      rw [this]
      exact le_ciSup (Set.finite_range v).bddAbove _
  have hinf : (⨅ i, v i) = ordVal v r 0 := by
    apply le_antisymm
    · have : ordVal v r 0 = v (r.symm ⟨0, hn⟩) := by
        unfold ordVal; rw [dif_pos hn]
      rw [this]
      exact ciInf_le (Set.finite_range v).bddBelow _
    · apply le_ciInf
      intro i
      rw [v_eq v r i]
      exact ordVal_mono v r hm (by omega) (r i).2
  unfold OPT; rw [hsup, hinf]

lemma sum_telescope {n : ℕ} (v : Fin n → ℝ) (r : Fin n ≃ Fin n) (hn : 0 < n) :
    ∑ a ∈ Finset.Ico 1 n, (ordVal v r a - ordVal v r (a - 1)) = ordVal v r (n - 1) - ordVal v r 0 := by
  have := Finset.sum_Ico_sub (fun a => ordVal v r a) (show 0 ≤ n - 1 by omega)
  -- ∑ Ico 1 n f(a) - f(a-1)
  have h2 : ∑ a ∈ Finset.Ico 1 n, (ordVal v r a - ordVal v r (a - 1))
      = ∑ k ∈ Finset.range (n - 1), (ordVal v r (k + 1) - ordVal v r k) := by
    rw [Finset.sum_Ico_eq_sum_range]
    rw [show n - 1 = n - 1 from rfl]
    apply Finset.sum_congr rfl
    intro k _; simp [add_comm]
  rw [h2, Finset.sum_range_sub (fun k => ordVal v r k)]


lemma tele_Ico (f : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hmn : m ≤ n) :
    ∑ a ∈ Finset.Ico m n, (f a - f (a - 1)) = f (n - 1) - f (m - 1) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    have : n + 1 - 1 = n := by omega
    rw [this]
    have : n ≥ 1 := by omega
    ring

/-- the key identity for two ranks -/
lemma pair_identity {n : ℕ} (v : Fin n → ℝ) (r : Fin n ≃ Fin n) (ρ₁ ρ₂ : ℕ) (h : ρ₁ < ρ₂) (h2 : ρ₂ < n) :
    ∑ a ∈ Finset.Ico 1 n, (ordVal v r a - ordVal v r (a - 1)) *
        (if decide (ρ₁ < a) ≠ decide (ρ₂ < a) then (1:ℝ) else 0)
      = ordVal v r ρ₂ - ordVal v r ρ₁ := by
  have : ∀ a ∈ Finset.Ico 1 n, (ordVal v r a - ordVal v r (a - 1)) *
        (if decide (ρ₁ < a) ≠ decide (ρ₂ < a) then (1:ℝ) else 0)
      = if a ∈ Finset.Ico (ρ₁ + 1) (ρ₂ + 1) then (ordVal v r a - ordVal v r (a - 1)) else 0 := by
    intro a ha
    by_cases hc : a ∈ Finset.Ico (ρ₁ + 1) (ρ₂ + 1)
    · rw [if_pos hc]; simp only [Finset.mem_Ico] at hc
      have : decide (ρ₁ < a) ≠ decide (ρ₂ < a) := by simp; omega
      simp [this]
    · rw [if_neg hc]; simp only [Finset.mem_Ico] at hc
      have : ¬ (decide (ρ₁ < a) ≠ decide (ρ₂ < a)) := by simp; omega
      simp [this]
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
  have hf : (Finset.Ico 1 n).filter (fun a => a ∈ Finset.Ico (ρ₁ + 1) (ρ₂ + 1)) = Finset.Ico (ρ₁ + 1) (ρ₂ + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hf, tele_Ico _ (ρ₁ + 1) (by omega) (ρ₂ + 1) (by omega)]
  simp

end RandOrderSort.Dev.L417
end

section
namespace RandOrderSort
open RandOrderSort RandOrderSort.Dev.L417

lemma Dev_L417_ratio {n : ℕ} (v : Fin n → ℝ) (r : Fin n ≃ Fin n)
    (hm : ∀ i j, r i < r j → v i ≤ v j) (hO : 0 < OPT v) (e : Equiv.Perm (Fin n)) :
    placeRatio v e = ∑ a ∈ Finset.Ico 1 n,
        (ordVal v r a - ordVal v r (a - 1)) / OPT v * (placeCa r e a : ℝ) := by
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    simp [OPT] at hO
  unfold placeRatio
  rw [if_pos hO]
  -- termwise
  have key : ∀ i ∈ Finset.range (n - 1), |placeVal v e (i + 1) - placeVal v e i| =
      ∑ a ∈ Finset.Ico 1 n, (ordVal v r a - ordVal v r (a - 1)) *
        (if (if h : i + 1 < n then
            decide ((r (e ⟨i, by omega⟩)).1 < a) ≠ decide ((r (e ⟨i + 1, h⟩)).1 < a)
          else false) then (1:ℝ) else 0) := by
    intro i hi
    have hi1 : i + 1 < n := by simp at hi; omega
    have hi0 : i < n := by omega
    simp only [dif_pos hi1]
    have e1 : placeVal v e i = ordVal v r (r (e ⟨i, hi0⟩)).1 := by
      unfold placeVal; rw [dif_pos hi0]; exact v_eq v r _
    have e2 : placeVal v e (i+1) = ordVal v r (r (e ⟨i+1, hi1⟩)).1 := by
      unfold placeVal; rw [dif_pos hi1]; exact v_eq v r _
    rw [e1, e2]
    have hne : (r (e ⟨i, hi0⟩)).1 ≠ (r (e ⟨i+1, hi1⟩)).1 := by
      intro h
      have := r.injective (Fin.ext h)
      have := e.injective this
      simp [Fin.ext_iff] at this
    rcases lt_or_gt_of_ne hne with h | h
    · rw [pair_identity v r _ _ h (r (e ⟨i+1, hi1⟩)).2]
      have := ordVal_mono v r hm h.le (r (e ⟨i+1, hi1⟩)).2
      rw [abs_of_nonneg (by linarith)]
    · have h' := pair_identity v r _ _ h (r (e ⟨i, hi0⟩)).2
      have hh : ∀ a, (decide ((r (e ⟨i, hi0⟩)).1 < a) ≠ decide ((r (e ⟨i + 1, hi1⟩)).1 < a)) ↔
          (decide ((r (e ⟨i+1, hi1⟩)).1 < a) ≠ decide ((r (e ⟨i, hi0⟩)).1 < a)) := fun a => ne_comm
      simp only [hh]
      rw [h']
      have := ordVal_mono v r hm h.le (r (e ⟨i, hi0⟩)).2
      rw [abs_of_nonpos (by linarith)]; ring
  rw [Finset.sum_congr rfl key, Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  unfold placeCa
  rw [Finset.card_filter]
  push_cast
  rw [← Finset.mul_sum, div_mul_eq_mul_div]

theorem chk_lemma_4_17 : ∀ (n : ℕ) (v : Fin n → ℝ) (r : Fin n ≃ Fin n),
    (∀ i j, r i < r j → v i ≤ v j) → 0 < OPT v →
      (∀ e : Equiv.Perm (Fin n),
        placeRatio v e = ∑ a ∈ Finset.Ico 1 n,
          (ordVal v r a - ordVal v r (a - 1)) / OPT v * (placeCa r e a : ℝ)) ∧
      (∀ a ∈ Finset.Ico 1 n, 0 ≤ (ordVal v r a - ordVal v r (a - 1)) / OPT v) ∧
      ∑ a ∈ Finset.Ico 1 n, (ordVal v r a - ordVal v r (a - 1)) / OPT v = 1 ∧
      ∀ (θ : ℝ) (p : PMF (Equiv.Perm (Fin n))), ∃ a, 1 ≤ a ∧ a < n ∧
        ∑ e, (p e).toReal * Real.exp (θ * placeRatio v e) ≤
          ∑ e, (p e).toReal * Real.exp (θ * (placeCa r e a : ℝ)) := by
  intro n v r hm hO
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    simp [OPT] at hO
  have hopt := opt_eq hn v r hm
  have hw : ∀ a ∈ Finset.Ico 1 n, 0 ≤ (ordVal v r a - ordVal v r (a - 1)) / OPT v := by
    intro a ha
    simp only [Finset.mem_Ico] at ha
    have := ordVal_mono v r hm (show a - 1 ≤ a by omega) (by omega)
    exact div_nonneg (by linarith) hO.le
  have hsum : ∑ a ∈ Finset.Ico 1 n, (ordVal v r a - ordVal v r (a - 1)) / OPT v = 1 := by
    rw [← Finset.sum_div, sum_telescope v r hn, ← hopt, div_self hO.ne']
  refine ⟨Dev_L417_ratio v r hm hO, hw, hsum, ?_⟩
  intro θ p
  have hne : (Finset.Ico 1 n).Nonempty := by
    rcases Nat.lt_or_ge 1 n with h | h
    · exact ⟨1, by simp [h]⟩
    · exfalso
      have : n = 1 := by omega
      subst this
      have : ∑ a ∈ Finset.Ico 1 1, (ordVal v r a - ordVal v r (a - 1)) / OPT v = 0 := by simp
      rw [this] at hsum; norm_num at hsum
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image (Finset.Ico 1 n)
    (fun a => ∑ e, (p e).toReal * Real.exp (θ * (placeCa r e a : ℝ))) hne
  refine ⟨a₀, by simp at ha₀; omega, by simp at ha₀; omega, ?_⟩
  set w : ℕ → ℝ := fun a => (ordVal v r a - ordVal v r (a - 1)) / OPT v with hwdef
  have step : ∀ e, Real.exp (θ * placeRatio v e) ≤
      ∑ a ∈ Finset.Ico 1 n, w a * Real.exp (θ * (placeCa r e a : ℝ)) := by
    intro e
    have h1 := Dev_L417_ratio v r hm hO e
    have : θ * placeRatio v e = ∑ a ∈ Finset.Ico 1 n, w a * (θ * (placeCa r e a : ℝ)) := by
      rw [h1, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _; simp only [hwdef]; ring
    rw [this]
    have := convexOn_exp.map_sum_le (t := Finset.Ico 1 n) (w := w)
      (p := fun a => θ * (placeCa r e a : ℝ)) hw hsum (fun _ _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  calc ∑ e, (p e).toReal * Real.exp (θ * placeRatio v e)
      ≤ ∑ e, (p e).toReal * ∑ a ∈ Finset.Ico 1 n, w a * Real.exp (θ * (placeCa r e a : ℝ)) := by
        apply Finset.sum_le_sum; intro e _
        exact mul_le_mul_of_nonneg_left (step e) ENNReal.toReal_nonneg
    _ = ∑ a ∈ Finset.Ico 1 n, w a * ∑ e, (p e).toReal * Real.exp (θ * (placeCa r e a : ℝ)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro e _; ring
    _ ≤ ∑ a ∈ Finset.Ico 1 n, w a * ∑ e, (p e).toReal * Real.exp (θ * (placeCa r e a₀ : ℝ)) := by
        apply Finset.sum_le_sum; intro a ha
        exact mul_le_mul_of_nonneg_left (hmax a ha) (hw a ha)
    _ = ∑ e, (p e).toReal * Real.exp (θ * (placeCa r e a₀ : ℝ)) := by
        rw [← Finset.sum_mul, hsum, one_mul]

end RandOrderSort
end

theorem solution : type_of% @RandOrderSort.chk_lemma_4_17 := @RandOrderSort.chk_lemma_4_17
