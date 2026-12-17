-- Prove2me | solution 1 for SwitchbackFLD.expected_price_normalized_average
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:03:34.823269+00:00
-- url     : https://prove2.me/submissions/75c70d41-ab70-4d83-b72f-c242e58fe3e1

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD
private theorem path_fubini {K T : ℕ} (f : Fin T → Fin (K+1) → ℝ) :
    ∑ i : Fin T → Fin (K+1), ∏ j, f j (i j) = ∏ j, ∑ i, f j i := by
  simpa using (Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset (Fin (K+1)))) f).symm

private theorem marginal {K T : ℕ} (q : Fin (K+1) → ℝ) (hs : ∑ i, q i = 1)
    (j : Fin T) (u : Fin (K+1)) :
    ∑ i : Fin T → Fin (K+1), (∏ k, q (i k)) * (if i j = u then 1 else 0) = q u := by
  classical
  let f (k : Fin T) (i : Fin (K+1)) := q i * (if k = j then (if i = u then 1 else 0) else 1)
  calc
    _ = ∑ i : Fin T → Fin (K+1), ∏ k, f k (i k) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, Finset.prod_mul_distrib]
      simp
    _ = _ := path_fubini f
    _ = q u := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      have hz : ∏ x ∈ Finset.univ.erase j, ∑ i, f x i = 1 := by
        apply Finset.prod_eq_one
        intro x hx
        simpa [f,(Finset.mem_erase.mp hx).1] using hs
      rw [hz,one_mul]
      simp [f]

theorem solution {K T : ℕ} (q : Fin (K+1) → ℝ) (hs : ∑ i, q i = 1)
    (u : Fin (K+1)) (hu : q u ≠ 0) (a : ℕ → ℝ) :
    ∑ i : Fin T → Fin (K+1), (∏ j, q (i j)) * agg q a (extendPath i) T u = cesaro a T := by
  classical
  unfold agg cesaro
  let w := fun i : Fin T → Fin (K+1) => ∏ j, q (i j)
  let b := fun (i : Fin T → Fin (K+1)) (t : ℕ) => if extendPath i (t-1) = u then (1 : ℝ) else 0
  change ∑ i, w i * (1 / (q u * T) * ∑ t ∈ Finset.Icc 1 T, a t * b i t) = _
  simp_rw [mul_left_comm (w _) (1 / _)]
  rw [← Finset.mul_sum]
  simp_rw [Finset.mul_sum, mul_left_comm (w _) (a _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have marg (t) (ht : t ∈ Finset.Icc 1 T) : ∑ i, w i * b i t = q u := by
    have hj : t-1 < T := by have := Finset.mem_Icc.mp ht; omega
    simpa only [w,b,extendPath,dif_pos hj] using marginal q hs (⟨t-1,hj⟩ : Fin T) u
  rw [Finset.sum_congr rfl (fun t ht => congrArg (a t * ·) (marg t ht)), ← Finset.sum_mul]
  simp [div_eq_inv_mul, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm, hu]
