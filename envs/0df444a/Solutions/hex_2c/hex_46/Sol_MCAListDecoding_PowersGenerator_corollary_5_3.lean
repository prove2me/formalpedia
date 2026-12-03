-- Prove2me | solution 1 for MCAListDecoding.PowersGenerator.corollary_5_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:50:54.79109+00:00
-- url     : https://prove2.me/submissions/4b4ee5a4-96e8-4097-b46e-2667020ea207

import Mathlib
import Definitions.hex_40.hex_87.Def_MCAListDecoding_PowersGenerator_Moments

open MCAListDecoding.PowersGenerator

/-- `∏_{m<j} max(t - m, 0)`: the falling factorial clipped below at `j - 1`. -/
noncomputable def clipFalling (j : ℕ) (t : ℝ) : ℝ :=
  ∏ m ∈ Finset.range j, max (t - (m : ℝ)) 0

lemma clipFalling_props (j : ℕ) :
    ConvexOn ℝ Set.univ (clipFalling j) ∧ Monotone (clipFalling j) ∧
      ∀ t, 0 ≤ clipFalling j t := by
  induction j with
  | zero =>
    refine ⟨?_, ?_, fun t => by simp [clipFalling]⟩
    · have : clipFalling 0 = fun _ => (1 : ℝ) := by funext t; simp [clipFalling]
      rw [this]; exact convexOn_const _ convex_univ
    · intro a b _; simp [clipFalling]
  | succ k ih =>
    obtain ⟨hc, hm, h0⟩ := ih
    have hfac_c : ConvexOn ℝ Set.univ (fun t : ℝ => max (t - (k : ℝ)) 0) :=
      ((convexOn_id convex_univ).sub (concaveOn_const _ convex_univ)).sup
        (convexOn_const _ convex_univ)
    have hfac_m : Monotone (fun t : ℝ => max (t - (k : ℝ)) 0) :=
      fun a b hab => max_le_max (by linarith) le_rfl
    have heq : clipFalling (k + 1) = clipFalling k * fun t => max (t - (k : ℝ)) 0 := by
      funext t; simp [clipFalling, Finset.prod_range_succ]
    rw [heq]
    refine ⟨hc.mul hfac_c (fun x _ => h0 x) (fun x _ => le_max_right _ _)
      ((hm.monovary hfac_m).monovaryOn _), ?_, ?_⟩
    · exact hm.mul hfac_m (fun x => h0 x) (fun x => le_max_right _ _)
    · intro t; exact mul_nonneg (h0 t) (le_max_right _ _)

lemma clipFalling_nat (j c : ℕ) : clipFalling j (c : ℝ) = ((c.descFactorial j : ℕ) : ℝ) := by
  induction j with
  | zero => simp [clipFalling]
  | succ k ih =>
    have : clipFalling (k + 1) (c : ℝ) = clipFalling k c * max ((c : ℝ) - k) 0 := by
      simp [clipFalling, Finset.prod_range_succ]
    rw [this, ih, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    congr 1
    rcases le_or_gt k c with h | h
    · rw [Nat.cast_sub h, max_eq_left (by simpa using h)]
    · have hc : (c : ℝ) < k := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h.le, max_eq_right (by linarith)]
      simp

lemma clipFalling_real (j : ℕ) (y : ℝ) (hy : (j : ℝ) ≤ y) :
    clipFalling j y = realFalling y j := by
  unfold clipFalling realFalling
  refine Finset.prod_congr rfl fun m hm => max_eq_left ?_
  have : (m : ℝ) < j := by exact_mod_cast Finset.mem_range.mp hm
  linarith

theorem lemma_5_2_aux {ι : Type*} {n : ℕ} (S : Finset ι) (A : ι → Finset (Fin n)) (γ : ℝ)
    (hM : 1 ≤ S.card) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h5 : (S.card : ℝ) * (1 - γ) ≤ (1 / (n : ℝ)) * ∑ x ∈ S, ((A x).card : ℝ))
    (j : ℕ) (hj1 : 1 ≤ j) (hjM : j ≤ S.card) (hjγ : (j : ℝ) ≤ (S.card : ℝ) * (1 - γ)) :
    realFalling ((S.card : ℝ) * (1 - γ)) j / ((S.card.descFactorial j : ℕ) : ℝ) ≤
      agreementMoment S A j := by
  classical
  obtain ⟨hconv, hmono, -⟩ := clipFalling_props j
  have hn : (n : ℝ) ≠ 0 := by
    intro h
    rw [h, div_zero, zero_mul] at h5
    have : (0 : ℝ) < S.card * (1 - γ) :=
      mul_pos (by exact_mod_cast hM) (by linarith)
    linarith
  have hD : (0 : ℝ) < ((S.card.descFactorial j : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hjM
  -- double counting: ∑_x |A x| = ∑_i A_i
  have hdc : ∑ x ∈ S, ((A x).card : ℝ) = ∑ i : Fin n, ((coordCount S A i : ℕ) : ℝ) := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := (Finset.univ : Finset (Fin n))) (r := fun x i => i ∈ A x)
    have h' : ∑ x ∈ S, (A x).card = ∑ i : Fin n, coordCount S A i := by
      convert this using 2 with x _ i _
      · simp [Finset.bipartiteAbove]
      · simp [Finset.bipartiteBelow, coordCount]
    exact_mod_cast h'
  set mean : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, ((coordCount S A i : ℕ) : ℝ) with hmean
  have hymean : (S.card : ℝ) * (1 - γ) ≤ mean := by rw [hmean, ← hdc]; exact h5
  have hnpos : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn)
  have hJ := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin n => 1 / (n : ℝ))
    (p := fun i => ((coordCount S A i : ℕ) : ℝ)) (fun _ _ => by positivity)
    (by simp [Finset.card_univ]; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← hmean] at hJ
  simp only [clipFalling_nat] at hJ
  unfold agreementMoment
  rw [← Finset.sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hD.le
  rw [← clipFalling_real j _ hjγ]
  exact (hmono hymean).trans hJ

theorem solution {ι : Type*} {n : ℕ} (S : Finset ι) (A : ι → Finset (Fin n)) (γ : ℝ)
    (hM : 1 ≤ S.card) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h5 : (S.card : ℝ) * (1 - γ) ≤ (1 / (n : ℝ)) * ∑ x ∈ S, ((A x).card : ℝ))
    (j : ℕ) (hj1 : 1 ≤ j) (hjM : 2 * j ≤ S.card) (hhalf : 1 / 2 < 1 - γ) :
    1 - γ - ((j : ℝ) - 1) * γ / ((S.card : ℝ) - j + 1) ≤
      agreementMoment S A j ^ ((1 : ℝ) / (j : ℝ)) := by
  set M : ℝ := (S.card : ℝ) with hMdef
  have hjMr : (2 * j : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hjM
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjγ : (j : ℝ) ≤ M * (1 - γ) := by nlinarith
  have hmom := lemma_5_2_aux S A γ hM hγ0 hγ1 h5 j hj1 (by omega) hjγ
  have hμ0 : 0 ≤ agreementMoment S A j := by
    unfold agreementMoment
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set b : ℝ := 1 - γ - ((j : ℝ) - 1) * γ / (M - j + 1) with hb
  rcases le_or_gt b 0 with hb0 | hb0
  · exact hb0.trans (Real.rpow_nonneg hμ0 _)
  have hden : ((S.card.descFactorial j : ℕ) : ℝ) = realFalling M j := by
    rw [← clipFalling_nat, clipFalling_real j _ (by exact_mod_cast (by omega : j ≤ S.card))]
  rw [hden] at hmom
  have hprod : b ^ j ≤ realFalling (M * (1 - γ)) j / realFalling M j := by
    unfold realFalling
    rw [← Finset.prod_div_distrib]
    calc b ^ j = ∏ _m ∈ Finset.range j, b := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => hb0.le)
        intro m hm
        have hmj : (m : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.mp hm
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hd1 : 0 < M - j + 1 := by linarith
        have hd2 : M - j + 1 ≤ M - m := by linarith
        have hkey : (m : ℝ) * γ / (M - m) ≤ ((j : ℝ) - 1) * γ / (M - j + 1) :=
          div_le_div₀ (by nlinarith) (by nlinarith) hd1 hd2
        have heq : (M * (1 - γ) - m) / (M - m) = 1 - γ - m * γ / (M - m) := by
          have hne : M - m ≠ 0 := by linarith
          field_simp; ring
        rw [heq, hb]; linarith
  have hbj : b ^ j ≤ agreementMoment S A j := hprod.trans hmom
  have hjne : j ≠ 0 := by omega
  calc b = (b ^ j) ^ ((1 : ℝ) / (j : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast hb0.le hjne]
    _ ≤ agreementMoment S A j ^ ((1 : ℝ) / (j : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hbj (by positivity)
