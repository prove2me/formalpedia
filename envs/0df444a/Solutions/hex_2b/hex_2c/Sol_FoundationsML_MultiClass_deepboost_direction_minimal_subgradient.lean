-- Prove2me | solution 1 for FoundationsML.MultiClass.deepboost_direction_minimal_subgradient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:33:06.769232+00:00
-- url     : https://prove2.me/submissions/e62d915b-07b6-467e-96f9-315399e28f00

import Mathlib

set_option maxHeartbeats 1000000 in
open Finset in
theorem solution {X : Type*} {m N : ℕ}
    (x : Fin m → X) (y : Fin m → ℝ) (h : Fin N → X → ℝ) (Λ : Fin N → ℝ)
    (Φ Φ' : ℝ → ℝ) (hΦ' : ∀ u, HasDerivAt Φ (Φ' u) u) (α : Fin N → ℝ) (j : Fin N) :
    let f : (Fin N → ℝ) → Fin m → ℝ := fun α i => ∑ l, α l * h l (x i)
    let F : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i, Φ (1 - y i * f α i)) +
      ∑ l, Λ l * |α l|
    let S : ℝ := ∑ i, Φ' (1 - y i * f α i)
    let D : Fin m → ℝ := fun i => Φ' (1 - y i * f α i) / S
    let ε : ℝ := (1 / 2) * (1 - ∑ i, D i * (y i * h j (x i)))
    let G : ℝ := -(1 / m) * ∑ i, Φ' (1 - y i * f α i) * (y i * h j (x i))
    let Dp : ℝ := G + Λ j * (if 0 ≤ α j then 1 else -1)
    let Dm : ℝ := G + Λ j * (if 0 < α j then 1 else -1)
    let d : ℝ := if α j ≠ 0 then (ε - 1 / 2) + Real.sign (α j) * (Λ j * m / (2 * S))
      else if |ε - 1 / 2| ≤ Λ j * m / (2 * S) then 0
      else (ε - 1 / 2) - Real.sign (ε - 1 / 2) * (Λ j * m / (2 * S))
    HasDerivWithinAt (fun η : ℝ => F (α + η • Pi.single j 1)) Dp (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun η : ℝ => F (α + η • Pi.single j 1)) Dm (Set.Iic 0) 0 ∧
    (0 < m → 0 < S → 0 ≤ Λ j → 2 * S / m * d = max Dm (min Dp 0)) ∧
    (0 ≤ Λ j → max 0 (max (-Dp) Dm) = |max Dm (min Dp 0)|) := by
  intro f F S D ε G Dp Dm d
  set c : Fin m → ℝ := fun i => y i * h j (x i) with hc
  have hfl : ∀ (t : ℝ) i, f (α + t • Pi.single j 1) i = f α i + t * h j (x i) := by
    intro t i
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [Pi.single_apply, hl]
    · simp
  have hreg : ∀ t : ℝ, ∑ l, Λ l * |(α + t • Pi.single j 1 : Fin N → ℝ) l| =
      (∑ l ∈ univ.erase j, Λ l * |α l|) + Λ j * |α j + t| := by
    intro t
    rw [← add_sum_erase _ _ (mem_univ j), add_comm]
    congr 1
    · apply sum_congr rfl; intro l hl
      have hlj : l ≠ j := ne_of_mem_erase hl
      simp [Pi.single_apply, hlj]
    · simp
  set C : ℝ := ∑ l ∈ univ.erase j, Λ l * |α l|
  have hfun : (fun η : ℝ => F (α + η • Pi.single j 1)) = fun η =>
      ((1 / m) * (∑ i, Φ (1 - y i * f α i - η * c i)) + C) + Λ j * |α j + η| := by
    funext η
    simp only [F]
    rw [hreg]
    have : ∀ i, 1 - y i * f (α + η • Pi.single j 1) i = 1 - y i * f α i - η * c i := by
      intro i; rw [hfl]; simp only [c]; ring
    simp_rw [this]; ring
  -- derivative of the smooth part
  have hsm : HasDerivAt (fun η : ℝ => (1 / m) * (∑ i, Φ (1 - y i * f α i - η * c i)) + C) G 0 := by
    have hterm : ∀ i, HasDerivAt (fun η : ℝ => Φ (1 - y i * f α i - η * c i))
        (Φ' (1 - y i * f α i) * (-(c i))) 0 := by
      intro i
      have hin : HasDerivAt (fun η : ℝ => 1 - y i * f α i - η * c i) (-(c i)) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const (c i)).const_sub (1 - y i * f α i)
        simpa using this
      have := (hΦ' (1 - y i * f α i - 0 * c i)).comp 0 hin
      simp only [zero_mul, sub_zero] at this
      exact this
    have hs := HasDerivAt.fun_sum (u := univ) (fun i _ => hterm i)
    have hs2 := (hs.const_mul (1 / (m : ℝ))).add_const C
    have hval : 1 / (m : ℝ) * (∑ i, Φ' (1 - y i * f α i) * -c i) = G := by
      simp only [G, c, mul_neg, sum_neg_distrib]; ring
    exact hs2.congr_deriv hval
  -- one-sided derivatives of the penalty
  have hpen_r : HasDerivWithinAt (fun η : ℝ => Λ j * |α j + η|)
      (Λ j * (if 0 ≤ α j then 1 else -1)) (Set.Ici 0) 0 := by
    apply HasDerivWithinAt.const_mul
    by_cases ha : 0 ≤ α j
    · rw [if_pos ha]
      have h1 : HasDerivWithinAt (fun η : ℝ => α j + η) 1 (Set.Ici 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (α j)).hasDerivWithinAt
      apply h1.congr
      · intro η hη; exact abs_of_nonneg (by simp at hη; linarith)
      · simp [abs_of_nonneg ha]
    · rw [if_neg ha]; push Not at ha
      have := (hasDerivAt_abs_neg (show α j + 0 < 0 by simpa using ha)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (α j))
      simp only [id, mul_one] at this
      exact this.hasDerivWithinAt
  have hpen_l : HasDerivWithinAt (fun η : ℝ => Λ j * |α j + η|)
      (Λ j * (if 0 < α j then 1 else -1)) (Set.Iic 0) 0 := by
    apply HasDerivWithinAt.const_mul
    by_cases ha : 0 < α j
    · rw [if_pos ha]
      have := (hasDerivAt_abs_pos (show 0 < α j + 0 by simpa using ha)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (α j))
      simp only [id, mul_one] at this
      exact this.hasDerivWithinAt
    · rw [if_neg ha]; push Not at ha
      have h1 : HasDerivWithinAt (fun η : ℝ => -(α j + η)) (-1) (Set.Iic 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (α j)).neg.hasDerivWithinAt
      apply h1.congr
      · intro η hη; exact abs_of_nonpos (by simp at hη; linarith)
      · simp [abs_of_nonpos ha]
  have hDmDp : 0 ≤ Λ j → Dm ≤ Dp := by
    intro hΛ
    simp only [Dm, Dp]
    split_ifs <;> nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfun]; exact hsm.hasDerivWithinAt.add hpen_r
  · rw [hfun]; exact hsm.hasDerivWithinAt.add hpen_l
  · intro hm hS hΛ
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    set K : ℝ := 2 * S / m with hK
    have hK0 : 0 < K := by positivity
    set e : ℝ := ε - 1 / 2 with he
    set cc : ℝ := Λ j * m / (2 * S) with hcc
    have hcc0 : 0 ≤ cc := by positivity
    have hG : G = K * e := by
      simp only [G, he, ε, D, hK]
      have : ∑ i, Φ' (1 - y i * f α i) / S * (y i * h j (x i)) =
          (∑ i, Φ' (1 - y i * f α i) * (y i * h j (x i))) / S := by
        rw [sum_div]; apply sum_congr rfl; intro i _; ring
      rw [this]; field_simp; ring
    have hΛK : Λ j = K * cc := by simp only [hK, hcc]; field_simp
    have hDp : Dp = K * e + K * cc * (if 0 ≤ α j then 1 else -1) := by
      simp only [Dp]; rw [hG, hΛK]
    have hDm : Dm = K * e + K * cc * (if 0 < α j then 1 else -1) := by
      simp only [Dm]; rw [hG, hΛK]
    rw [hDp, hDm]
    simp only [d]
    rcases lt_trichotomy (α j) 0 with ha | ha | ha
    · rw [if_pos ha.ne, Real.sign_of_neg ha, if_neg (not_le.2 ha), if_neg (not_lt.2 ha.le)]
      have : max (K * e + K * cc * -1) (min (K * e + K * cc * -1) 0) = K * e + K * cc * -1 := by
        simp only [max_def, min_def]; split_ifs <;> linarith
      rw [this]; ring
    · rw [if_neg (not_not.2 ha), ha, if_pos le_rfl, if_neg (lt_irrefl 0)]
      have aux : ∀ K e c : ℝ, 0 < K → 0 ≤ c → K * (if |e| ≤ c then 0 else e - Real.sign e * c) =
          max (K * e - K * c) (min (K * e + K * c) 0) := by
        intro K e c hK hc
        rcases lt_trichotomy e 0 with he | he | he
        · rw [Real.sign_of_neg he]
          simp only [max_def, min_def, abs_of_neg he]
          split_ifs <;> nlinarith
        · subst he; simp only [abs_zero, max_def, min_def]; split_ifs <;> nlinarith
        · rw [Real.sign_of_pos he]
          simp only [max_def, min_def, abs_of_pos he]
          split_ifs <;> nlinarith
      rw [aux K e cc hK0 hcc0]
      congr 1
      · ring
      · congr 1; ring
    · rw [if_pos ha.ne', Real.sign_of_pos ha, if_pos ha.le, if_pos ha]
      have : max (K * e + K * cc * 1) (min (K * e + K * cc * 1) 0) = K * e + K * cc * 1 := by
        simp only [max_def, min_def]; split_ifs <;> linarith
      rw [this]; ring
  · intro hΛ
    have := hDmDp hΛ
    rw [abs_eq_max_neg]
    simp only [max_def, min_def]
    split_ifs <;> linarith
