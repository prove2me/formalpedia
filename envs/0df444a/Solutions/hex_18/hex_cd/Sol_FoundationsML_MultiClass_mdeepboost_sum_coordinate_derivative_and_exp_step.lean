-- Prove2me | solution 1 for FoundationsML.MultiClass.mdeepboost_sum_coordinate_derivative_and_exp_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:51:50.443637+00:00
-- url     : https://prove2.me/submissions/e1c191da-6e4a-482e-80a6-c5763f97e7b4

import Mathlib

open Finset in
theorem solution {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {m N : ℕ}
    (x : Fin m → X) (y : Fin m → L) (h : Fin N → X → L → ℝ) (Λ : Fin N → ℝ)
    (Φ Φ' : ℝ → ℝ) (hΦ' : ∀ u, HasDerivAt Φ (Φ' u) u) (α : Fin N → ℝ) (k : Fin N) :
    let g : (Fin N → ℝ) → Fin m → L → ℝ := fun α i l => ∑ j, α j * (h j (x i) (y i) - h j (x i) l)
    let Fsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      ∑ l ∈ univ.erase (y i), Φ (1 - g α i l)) + ∑ j, Λ j * α j
    let S : ℝ := ∑ i, ∑ l ∈ univ.erase (y i), Φ' (1 - g α i l)
    let D : Fin m → L → ℝ := fun i l => Φ' (1 - g α i l) / S
    let ε : ℝ := (1 / 2) * (1 - ∑ i, ∑ l ∈ univ.erase (y i), D i l * (h k (x i) (y i) - h k (x i) l))
    HasDerivAt (fun η : ℝ => Fsum (α + η • Pi.single k 1))
      (-(1 / m) * (∑ i, ∑ l ∈ univ.erase (y i),
        Φ' (1 - g α i l) * (h k (x i) (y i) - h k (x i) l)) + Λ k) 0 ∧
    (S ≠ 0 → -(1 / m) * (∑ i, ∑ l ∈ univ.erase (y i),
        Φ' (1 - g α i l) * (h k (x i) (y i) - h k (x i) l)) + Λ k = S / m * (2 * ε - 1) + Λ k) ∧
    (Φ = Real.exp → Φ' = Real.exp → 0 < m →
      (∀ i, ∀ l ∈ univ.erase (y i), h k (x i) (y i) - h k (x i) l = 1 ∨
        h k (x i) (y i) - h k (x i) l = -1) → 0 < ε → ε < 1 →
      let η : ℝ := Real.log (-(Λ k * m / (2 * ε * S)) +
        Real.sqrt ((Λ k * m / (2 * ε * S)) ^ 2 + (1 - ε) / ε))
      ∀ η' : ℝ, Fsum (α + η • Pi.single k 1) ≤ Fsum (α + η' • Pi.single k 1)) := by
  intro g Fsum S D ε
  set d : Fin m → L → ℝ := fun i l => h k (x i) (y i) - h k (x i) l with hd
  -- g along the coordinate direction
  have hgline : ∀ (η : ℝ) i l, g (α + η • Pi.single k 1) i l = g α i l + η * d i l := by
    intro η i l
    simp only [g, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  have hlinline : ∀ η : ℝ, ∑ j, Λ j * (α + η • Pi.single k 1 : Fin N → ℝ) j = ∑ j, Λ j * α j + Λ k * η := by
    intro η
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  have hline : ∀ η : ℝ, Fsum (α + η • Pi.single k 1) = (1 / m) * (∑ i, ∑ l ∈ univ.erase (y i),
      Φ (1 - g α i l - η * d i l)) + (∑ j, Λ j * α j + Λ k * η) := by
    intro η
    simp only [Fsum]
    rw [hlinline]
    congr 2
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro l _
    rw [hgline]; ring_nf
  have hderiv : HasDerivAt (fun η : ℝ => Fsum (α + η • Pi.single k 1))
      (-(1 / m) * (∑ i, ∑ l ∈ univ.erase (y i), Φ' (1 - g α i l) * d i l) + Λ k) 0 := by
    have hfun : (fun η : ℝ => Fsum (α + η • Pi.single k 1)) = fun η => (1 / m) * (∑ i,
        ∑ l ∈ univ.erase (y i), Φ (1 - g α i l - η * d i l)) + (∑ j, Λ j * α j + Λ k * η) :=
      funext hline
    rw [hfun]
    have hterm : ∀ i l, HasDerivAt (fun η : ℝ => Φ (1 - g α i l - η * d i l))
        (Φ' (1 - g α i l) * (-(d i l))) 0 := by
      intro i l
      have hin : HasDerivAt (fun η : ℝ => 1 - g α i l - η * d i l) (-(d i l)) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const (d i l)).const_sub (1 - g α i l)
        simpa using this
      have := (hΦ' (1 - g α i l - 0 * d i l)).comp 0 hin
      simp only [zero_mul, sub_zero] at this
      exact this
    have hs := HasDerivAt.fun_sum (u := univ) (fun i _ => HasDerivAt.fun_sum (u := univ.erase (y i))
      (fun l _ => hterm i l))
    have hs2 := (hs.const_mul (1 / (m : ℝ))).add
      (((hasDerivAt_id (0 : ℝ)).const_mul (Λ k)).const_add (∑ j, Λ j * α j))
    have hval : 1 / (m : ℝ) * (∑ i, ∑ l ∈ univ.erase (y i), Φ' (1 - g α i l) * -d i l) + Λ k * 1 =
        -(1 / m) * (∑ i, ∑ l ∈ univ.erase (y i), Φ' (1 - g α i l) * d i l) + Λ k := by
      simp only [mul_neg, sum_neg_distrib, mul_one]; ring
    exact hs2.congr_deriv hval
  refine ⟨hderiv, ?_, ?_⟩
  · intro hS
    simp only [ε, D]
    have : ∑ i, ∑ l ∈ univ.erase (y i), Φ' (1 - g α i l) / S * d i l =
        (∑ i, ∑ l ∈ univ.erase (y i), Φ' (1 - g α i l) * d i l) / S := by
      rw [sum_div]; apply sum_congr rfl; intro i _; rw [sum_div]
      apply sum_congr rfl; intro l _; ring
    rw [this]
    field_simp
    ring
  · intro hΦe hΦ'e hm hpm hε0 hε1 η η'
    -- split the weighted sums according to the sign of d
    set P : ℝ := ∑ i, ∑ l ∈ univ.erase (y i), if d i l = 1 then Real.exp (1 - g α i l) else 0
    set Q : ℝ := ∑ i, ∑ l ∈ univ.erase (y i), if d i l = 1 then 0 else Real.exp (1 - g α i l)
    have hSPQ : S = P + Q := by
      simp only [S, P, Q, hΦ'e, ← sum_add_distrib]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro l _; split_ifs <;> ring
    have hdsum : ∑ i, ∑ l ∈ univ.erase (y i), Real.exp (1 - g α i l) * d i l = P - Q := by
      simp only [P, Q, ← sum_sub_distrib]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro l hl
      rcases hpm i l hl with h1 | h1
      · simp only [d] at h1 ⊢; norm_num [h1]
      · simp only [d] at h1 ⊢; norm_num [h1]
    have hP0 : 0 ≤ P := sum_nonneg fun i _ => sum_nonneg fun l _ => by
      split_ifs <;> positivity
    have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => sum_nonneg fun l _ => by
      split_ifs <;> positivity
    have hεPQ : ε * S = Q := by
      have hS0 : S ≠ 0 := by
        apply ne_of_gt
        simp only [S, hΦ'e]
        apply sum_pos (fun i _ => sum_pos (fun l _ => Real.exp_pos _) univ_nontrivial.erase_nonempty)
        exact ⟨⟨0, hm⟩, mem_univ _⟩
      simp only [ε, D]
      have : ∑ i, ∑ l ∈ univ.erase (y i), Φ' (1 - g α i l) / S * d i l = (P - Q) / S := by
        rw [← hdsum, sum_div]; apply sum_congr rfl; intro i _; rw [sum_div]
        apply sum_congr rfl; intro l _; rw [hΦ'e]; ring
      rw [this]; field_simp; rw [hSPQ]; ring
    have hS0 : 0 < S := by
      simp only [S, hΦ'e]
      apply sum_pos (fun i _ => sum_pos (fun l _ => Real.exp_pos _) univ_nontrivial.erase_nonempty)
      exact ⟨⟨0, hm⟩, mem_univ _⟩
    have hQpos : 0 < Q := by rw [← hεPQ]; positivity
    have hPpos : 0 < P := by
      have : (1 - ε) * S = P := by linarith [hSPQ]
      rw [← this]; apply mul_pos <;> linarith
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    -- the line function
    have hexpline : ∀ t : ℝ, Fsum (α + t • Pi.single k 1) =
        (1 / m) * (P * Real.exp (-t) + Q * Real.exp t) + (∑ j, Λ j * α j + Λ k * t) := by
      intro t
      rw [hline]
      congr 2
      simp only [P, Q, mul_sum, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro l hl
      rw [hΦe]
      rcases hpm i l hl with h1 | h1
      · have h1' : d i l = 1 := h1
        simp only [h1', if_true, sub_eq_add_neg, Real.exp_add]; ring
      · have h1' : d i l = -1 := h1
        have hne1 : ¬ ((-1 : ℝ) = 1) := by norm_num
        simp only [h1', hne1, if_false, sub_eq_add_neg, Real.exp_add]; ring_nf
    -- the optimal point
    set A : ℝ := Λ k * m / (2 * ε * S) with hA
    have hA' : A = Λ k * m / (2 * Q) := by rw [hA, ← hεPQ]; ring
    have hPQ : (1 - ε) / ε = P / Q := by
      rw [← hεPQ]; field_simp; linarith [hSPQ]
    set r : ℝ := Real.sqrt (A ^ 2 + (1 - ε) / ε) with hr
    have hr2 : r ^ 2 = A ^ 2 + P / Q := by
      rw [hr, Real.sq_sqrt (by rw [hPQ]; positivity), hPQ]
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hu : 0 < -A + r := by
      have hgt : A ^ 2 < r ^ 2 := by rw [hr2]; have : 0 < P / Q := by positivity
                                     linarith
      nlinarith [abs_lt_of_sq_lt_sq' hgt hr0 |>.2, sq_nonneg (A - r)]
    have hη : Real.exp η = -A + r := Real.exp_log hu
    have hquad : Q * Real.exp η ^ 2 + Λ k * m * Real.exp η - P = 0 := by
      rw [hη]
      have hΛ : Λ k * m = 2 * Q * A := by rw [hA']; field_simp
      rw [hΛ]
      have : Q * r ^ 2 = Q * A ^ 2 + P := by rw [hr2]; field_simp
      nlinarith [this]
    rw [hexpline, hexpline]
    -- tangent-line inequalities for exp
    have e1 : Real.exp (-η') ≥ Real.exp (-η) * (1 - (η' - η)) := by
      have : Real.exp (-η') = Real.exp (-η) * Real.exp (-(η' - η)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(η' - η))])
        (Real.exp_pos _).le
    have e2 : Real.exp η' ≥ Real.exp η * (1 + (η' - η)) := by
      have : Real.exp η' = Real.exp η * Real.exp (η' - η) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (η' - η)])
        (Real.exp_pos _).le
    have hEη : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    -- first-order condition: -P e^{-η} + Q e^{η} + Λ_k m = 0
    have hfoc : -P * Real.exp (-η) + Q * Real.exp η + Λ k * m = 0 := by
      have hpos := Real.exp_pos η
      have : (-P * Real.exp (-η) + Q * Real.exp η + Λ k * m) * Real.exp η = 0 := by
        have : -P * (Real.exp (-η) * Real.exp η) + Q * Real.exp η ^ 2 + Λ k * m * Real.exp η = 0 := by
          rw [hEη]; linarith [hquad]
        linarith [this]
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hpos.ne'
    have key : P * Real.exp (-η) + Q * Real.exp η + Λ k * m * η ≤
        P * Real.exp (-η') + Q * Real.exp η' + Λ k * m * η' := by
      have h1 := mul_le_mul_of_nonneg_left e1 hPpos.le
      have h2 := mul_le_mul_of_nonneg_left e2 hQpos.le
      have hd : (-P * Real.exp (-η) + Q * Real.exp η + Λ k * m) * (η' - η) = 0 := by
        rw [hfoc]; ring
      linarith [hd, h1, h2]
    have : (1 / (m : ℝ)) * (P * Real.exp (-η) + Q * Real.exp η) + Λ k * η ≤
        (1 / (m : ℝ)) * (P * Real.exp (-η') + Q * Real.exp η') + Λ k * η' := by
      have h2 : (1 / (m : ℝ)) * (P * Real.exp (-η) + Q * Real.exp η + Λ k * m * η) ≤
          (1 / (m : ℝ)) * (P * Real.exp (-η') + Q * Real.exp η' + Λ k * m * η') :=
        mul_le_mul_of_nonneg_left key (by positivity)
      have h3 : ∀ t : ℝ, (1 / (m : ℝ)) * (P * Real.exp (-t) + Q * Real.exp t + Λ k * m * t) =
          (1 / (m : ℝ)) * (P * Real.exp (-t) + Q * Real.exp t) + Λ k * t := by
        intro t; field_simp
      rw [h3, h3] at h2; exact h2
    linarith
