-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:32:54.327152+00:00
-- url     : https://prove2.me/submissions/fd9baffb-e5a0-4320-a7db-6d08e3de4b77

import Definitions.hex_66.hex_8f.Def_AlmostLinSubsetSum_Main_Basic

set_option autoImplicit false

open AlmostLinSubsetSum.Main
open scoped BigOperators

open Classical in
theorem solution {d n : ℕ} (v : Fin n → Fin d → ℤ) (τ : ℕ) (hτ : 1 ≤ τ)
    (g : Fin d → Fin d → ℝ) (Jz : Finset (Fin d))
    (hwin : ∀ j, j ∉ Jz → ∀ i, |g j ⬝ᵥ toReal (v i)| ≤ 1 / (τ : ℝ))
    (xbar : Finset (Fin n))
    (hxbar : ∀ x : Finset (Fin n),
      ∑ j ∈ Jz, g j ⬝ᵥ toReal (∑ i ∈ x, v i) ≤ ∑ j ∈ Jz, g j ⬝ᵥ toReal (∑ i ∈ xbar, v i))
    (t : Fin d → ℤ)
    (ht : ∀ j ∈ Jz,
      0 ≤ supportFn (zonotope Finset.univ (fun i => toReal (v i))) (g j) - g j ⬝ᵥ toReal t ∧
      supportFn (zonotope Finset.univ (fun i => toReal (v i))) (g j) - g j ⬝ᵥ toReal t ≤ 2)
    (Y : Finset (Fin n))
    (hY : ∑ i ∈ Y, reanchor xbar v i = t - ∑ i ∈ xbar, v i) :
    ((Y.filter (fun i => ∃ j, 2 / (τ : ℝ) < |g j ⬝ᵥ toReal (reanchor xbar v i)|)).card : ℝ)
        ≤ 2 * d * τ ∧
    (∀ j ∈ Jz,
      ∑ i ∈ Y.filter (fun i => ∃ j, 2 / (τ : ℝ) < |g j ⬝ᵥ toReal (reanchor xbar v i)|),
        |g j ⬝ᵥ toReal (reanchor xbar v i)| ≤ 2 * (d + 1)) ∧
    (∀ j, j ∉ Jz →
      ∑ i ∈ Y.filter (fun i => ∃ j, 2 / (τ : ℝ) < |g j ⬝ᵥ toReal (reanchor xbar v i)|),
        |g j ⬝ᵥ toReal (reanchor xbar v i)| ≤
        ((Y.filter (fun i => ∃ j, 2 / (τ : ℝ) < |g j ⬝ᵥ toReal (reanchor xbar v i)|)).card : ℝ)
          / τ ∧
      ((Y.filter (fun i => ∃ j, 2 / (τ : ℝ) < |g j ⬝ᵥ toReal (reanchor xbar v i)|)).card : ℝ)
          / τ ≤ 2 * d) := by
  classical
  let a (i : Fin n) (j : Fin d) := g j ⬝ᵥ toReal (reanchor xbar v i)
  let X := Y.filter (fun i => ∃ j, 2 / (τ : ℝ) < |a i j|)
  let point (T : Finset (Fin n)) := ∑ i ∈ T, toReal (v i)
  have cast_sum (T : Finset (Fin n)) (w : Fin n → Fin d → ℤ) :
      toReal (∑ i ∈ T, w i) = ∑ i ∈ T, toReal (w i) := by
    ext j
    simp [toReal, Finset.sum_apply, Int.cast_sum]
  have flip_sum (T : Finset (Fin n)) :
      point ((xbar \ T) ∪ (T \ xbar)) =
        point xbar + ∑ i ∈ T, toReal (reanchor xbar v i) := by
    have full (T : Finset (Fin n)) (f : Fin n → Fin d → ℝ) :
        (∑ i ∈ T, f i) = ∑ i, if i ∈ T then f i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    dsimp only [point]
    rw [full ((xbar \ T) ∪ (T \ xbar)) (fun i => toReal (v i)),
      full xbar (fun i => toReal (v i)), full T (fun i => toReal (reanchor xbar v i)),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have neg (w : Fin d → ℤ) : toReal (-w) = -toReal w := by
      ext j
      simp [toReal]
    by_cases h : i ∈ xbar <;> by_cases hT : i ∈ T <;>
      simp [h, hT, reanchor, neg]
  have item (i : Fin n) : ∑ j ∈ Jz, a i j ≤ 0 := by
    have h := hxbar ((xbar \ {i}) ∪ ({i} \ xbar))
    simp only [cast_sum _ v] at h
    change (∑ j ∈ Jz, g j ⬝ᵥ point _) ≤ ∑ j ∈ Jz, g j ⬝ᵥ point xbar at h
    rw [flip_sum] at h
    simp only [Finset.sum_singleton, dotProduct_add, Finset.sum_add_distrib] at h
    linarith [h]
  let Z := zonotope Finset.univ (fun i => toReal (v i))
  have support (j : Fin d) (T : Finset (Fin n)) :
      g j ⬝ᵥ point T ≤ supportFn Z (g j) := by
    have hmem : point T ∈ Z := by
      refine ⟨fun i => if i ∈ T then 1 else 0, ?_, ?_⟩
      · intro i _
        by_cases hi : i ∈ T <;> simp [hi]
      · change (∑ i ∈ T, toReal (v i)) =
          ∑ i, (if i ∈ T then (1 : ℝ) else 0) • toReal (v i)
        conv_rhs =>
          congr
          · skip
          · ext i
            rw [ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hb : BddAbove ((fun x => g j ⬝ᵥ x) '' Z) := by
      refine ⟨∑ i, |g j ⬝ᵥ toReal (v i)|, ?_⟩
      rintro _ ⟨x, ⟨c, hc, rfl⟩, rfl⟩
      simp only [dotProduct_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [dotProduct_smul]
      have h := hc i hi
      change c i * (g j ⬝ᵥ toReal (v i)) ≤ _
      calc
        _ ≤ c i * |g j ⬝ᵥ toReal (v i)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) h.1
        _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) h.2
    exact le_csSup hb ⟨_, hmem, rfl⟩
  have target (j : Fin d) : g j ⬝ᵥ toReal t = g j ⬝ᵥ point xbar + ∑ i ∈ Y, a i j := by
    change _ = _ + _
    have hv : t = (∑ i ∈ xbar, v i) + ∑ i ∈ Y, reanchor xbar v i := by
      rw [hY]
      abel
    calc
      _ = g j ⬝ᵥ (point xbar + ∑ i ∈ Y, toReal (reanchor xbar v i)) := by
        congr 1
        rw [hv]
        dsimp only [point]
        rw [← cast_sum xbar, ← cast_sum Y]
        ext k
        simp [toReal, Int.cast_add]
      _ = _ := by simp only [dotProduct_add, dotProduct_sum, a]
  have neg_bound (j : Fin d) (hj : j ∈ Jz) :
      ∑ i ∈ Y, max (-(a i j)) 0 ≤ 2 := by
    let T := Y.filter (fun i => 0 < a i j)
    have h := support j ((xbar \ T) ∪ (T \ xbar))
    rw [flip_sum, dotProduct_add, dotProduct_sum _ T] at h
    change g j ⬝ᵥ point xbar + ∑ i ∈ T, a i j ≤ _ at h
    have hsub : ∑ i ∈ Y, max (-(a i j)) 0 = (∑ i ∈ T, a i j) - ∑ i ∈ Y, a i j := by
      rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases ha : 0 < a i j
      · simp [ha, max_eq_right (show -(a i j) ≤ 0 by linarith)]
      · simp [ha, max_eq_left (show 0 ≤ -(a i j) by linarith)]
    rw [hsub]
    have hdepth := (ht j hj).2
    rw [target] at hdepth
    change _ - _ ≤ (2 : ℝ) at hdepth
    linarith
  let loss (i : Fin n) := ∑ j ∈ Jz, max (-(a i j)) 0
  have loss_nonneg (i : Fin n) : 0 ≤ loss i :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  have total : ∑ i ∈ X, loss i ≤ 2 * d := by
    calc
      _ ≤ ∑ i ∈ Y, loss i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => loss_nonneg i)
      _ = ∑ j ∈ Jz, ∑ i ∈ Y, max (-(a i j)) 0 := Finset.sum_comm
      _ ≤ ∑ _j ∈ Jz, (2 : ℝ) := Finset.sum_le_sum neg_bound
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        gcongr
        exact_mod_cast (Jz.card_le_univ.trans_eq (Fintype.card_fin d))
  have abs_le_loss (i : Fin n) (j : Fin d) (hj : j ∈ Jz) : |a i j| ≤ loss i := by
    have single (k : Fin d) (hk : k ∈ Jz) : max (-(a i k)) 0 ≤ loss i :=
      Finset.single_le_sum (f := fun l => max (-(a i l)) 0) (fun _ _ => le_max_right _ _) hk
    by_cases ha : 0 ≤ a i j
    · rw [abs_of_nonneg ha]
      have hs : ∑ k ∈ Jz, max (a i k) 0 ≤ loss i := by
        have heq : ∑ k ∈ Jz, (max (a i k) 0 - max (-(a i k)) 0) = ∑ k ∈ Jz, a i k := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : 0 ≤ a i k
          · simp [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk)]
          · simp [max_eq_right (le_of_not_ge hk), max_eq_left (neg_nonneg.mpr (le_of_not_ge hk))]
        rw [Finset.sum_sub_distrib] at heq
        have h := item i
        change _ ≤ ∑ k ∈ Jz, max (-(a i k)) 0
        linarith
      exact (le_max_left _ _).trans
        ((Finset.single_le_sum (fun _ _ => le_max_right _ _) hj).trans hs)
    · rw [abs_of_neg (lt_of_not_ge ha)]
      exact (le_max_left _ _).trans (single j hj)
  have window (i : Fin n) (j : Fin d) (hj : j ∉ Jz) : |a i j| ≤ 1 / (τ : ℝ) := by
    have h := hwin j hj i
    have neg (w : Fin d → ℤ) : toReal (-w) = -toReal w := by
      ext k
      simp [toReal]
    by_cases hi : i ∈ xbar <;>
      simpa [a, reanchor, hi, neg, dotProduct_neg] using h
  have hτpos : (0 : ℝ) < τ := by exact_mod_cast (show 0 < τ by omega)
  have card_bound : (X.card : ℝ) ≤ 2 * d * τ := by
    have per_item : ∀ i ∈ X, 1 / (τ : ℝ) ≤ loss i := by
      intro i hi
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
      have hjz : j ∈ Jz := by
        by_contra hz
        have hw := window i j hz
        have hdiv : (1 : ℝ) / τ ≤ 2 / τ := by gcongr <;> norm_num
        linarith
      have hdiv : (1 : ℝ) / τ ≤ 2 / τ := by gcongr <;> norm_num
      exact hdiv.trans (hj.le.trans (abs_le_loss i j hjz))
    have hl := (Finset.sum_le_sum per_item).trans total
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_one_div] at hl
    exact (div_le_iff₀ hτpos).mp hl
  change (X.card : ℝ) ≤ _ ∧ (∀ j ∈ Jz, ∑ i ∈ X, |a i j| ≤ _) ∧
    ∀ j ∉ Jz, (∑ i ∈ X, |a i j| ≤ (X.card : ℝ) / τ) ∧ (X.card : ℝ) / τ ≤ 2 * d
  refine ⟨card_bound, ?_, ?_⟩
  · intro j hj
    have h := (Finset.sum_le_sum (s := X) (fun i _ => abs_le_loss i j hj)).trans total
    linarith
  · intro j hj
    refine ⟨?_, (div_le_iff₀ hτpos).mpr card_bound⟩
    calc
      _ ≤ ∑ _i ∈ X, (1 / (τ : ℝ)) := Finset.sum_le_sum fun i _ => window i j hj
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]

