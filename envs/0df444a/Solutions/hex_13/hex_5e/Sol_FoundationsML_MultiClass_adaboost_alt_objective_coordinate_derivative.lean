-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_alt_objective_coordinate_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:12:55.590432+00:00
-- url     : https://prove2.me/submissions/6f814417-c753-458c-ad17-62bf6cd5632a

import Mathlib

theorem solution {X : Type*} (k m N : ℕ) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ) :
    let G : (Fin N → ℝ) → ℝ := fun a => ∑ i, Real.exp (-((1 / (k : ℝ)) *
      ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l)))
    Differentiable ℝ G ∧
    ∀ (a : Fin N → ℝ) (j0 : Fin N),
      HasDerivAt (fun t : ℝ => G (a + t • (Pi.single j0 (1 : ℝ) : Fin N → ℝ)))
        (-(∑ i, Real.exp (-((1 / (k : ℝ)) *
          ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l))) *
          ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l)))) 0 := by
  intro G
  constructor
  · intro a
    simp only [G]
    fun_prop
  · intro a j0
    -- the exponent is affine in t
    have hlin : ∀ (i : Fin m) (t : ℝ),
        -((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) *
          ∑ j, (a + t • (Pi.single j0 (1 : ℝ) : Fin N → ℝ)) j * h j (S i, l)) =
        -((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l)) +
          t * (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) := by
      intro i t
      have hj : ∀ l : Fin k, ∑ j, (a + t • (Pi.single j0 (1 : ℝ) : Fin N → ℝ)) j * h j (S i, l) =
          ∑ j, a j * h j (S i, l) + t * h j0 (S i, l) := by
        intro l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j0]
        · simp
        · intro b _ hb; simp [Pi.single_apply, hb]
        · simp
      simp only [hj, mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      have : ∀ l : Fin k, (if y i l then (1 : ℝ) else -1) * (t * h j0 (S i, l)) =
          t * ((if y i l then (1 : ℝ) else -1) * h j0 (S i, l)) := fun l => by ring
      simp only [this, ← Finset.mul_sum]
      ring
    have hfun : (fun t : ℝ => G (a + t • (Pi.single j0 (1 : ℝ) : Fin N → ℝ))) =
        fun t => ∑ i, Real.exp (-((1 / (k : ℝ)) *
          ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l)) +
          t * (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l)))) := by
      funext t; simp only [G, hlin]
    rw [hfun]
    have hd : ∀ i : Fin m, HasDerivAt (fun t : ℝ => Real.exp (-((1 / (k : ℝ)) *
          ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l)) +
          t * (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l)))))
        (Real.exp (-((1 / (k : ℝ)) *
          ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l))) *
          (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l)))) 0 := by
      intro i
      set c := -((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l))
      set u := -((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))
      have h1 : HasDerivAt (fun t : ℝ => c + t * u) u 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const u).const_add c
      have h2 := h1.exp
      simpa using h2
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
    refine this.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
