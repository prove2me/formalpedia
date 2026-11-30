-- Prove2me | solution 1 for FoundationsML.MultiClass.background_discriminative_optimality_order_preserving
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:41.394914+00:00
-- url     : https://prove2.me/submissions/e5ede9eb-2e33-4d06-ae30-8831d12990f4

import Mathlib

open Finset

theorem solution {K : ℕ} (ψ t s : ℝ → ℝ) (hψ : Differentiable ℝ ψ) (ht : Differentiable ℝ t)
    (hs : Differentiable ℝ s) (hs' : ∀ x, 0 < deriv s x)
    (hinc : ∀ a a' x x' : ℝ, 0 ≤ a → a < a' →
      a * deriv ψ x + deriv t x = 0 → a' * deriv ψ x' + deriv t x' = 0 → x < x')
    (q : Fin K → ℝ) (hq0 : ∀ c, 0 ≤ q c) (f : Fin K → ℝ)
    (hf : ∀ g : Fin K → ℝ, ∑ c, q c * ψ (f c) + s (∑ c, t (f c)) ≤
      ∑ c, q c * ψ (g c) + s (∑ c, t (g c))) :
    (∀ c, q c * deriv ψ (f c) + deriv s (∑ k, t (f k)) * deriv t (f c) = 0) ∧
    (∀ i j : Fin K, q i < q j → f i < f j) := by
  set μ := deriv s (∑ k, t (f k)) with hμ
  have hfoc : ∀ c, q c * deriv ψ (f c) + μ * deriv t (f c) = 0 := by
    intro c
    set R := ∑ k ∈ univ.erase c, q k * ψ (f k)
    set T := ∑ k ∈ univ.erase c, t (f k)
    have hW : ∀ x, ∑ k, q k * ψ (Function.update f c x k) +
        s (∑ k, t (Function.update f c x k)) = q c * ψ x + R + s (t x + T) := by
      intro x
      rw [← add_sum_erase _ _ (mem_univ c), ← add_sum_erase _ _ (mem_univ c)]
      have h1 : ∑ k ∈ univ.erase c, q k * ψ (Function.update f c x k) = R :=
        sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
      have h2 : ∑ k ∈ univ.erase c, t (Function.update f c x k) = T :=
        sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
      rw [h1, h2, Function.update_self]
    have hT : t (f c) + T = ∑ k, t (f k) := add_sum_erase univ (fun k => t (f k)) (mem_univ c)
    have hloc : IsLocalMin (fun x => q c * ψ x + R + s (t x + T)) (f c) := by
      refine Filter.Eventually.of_forall fun x => ?_
      have h := hf (Function.update f c x)
      rw [hW x] at h
      have h0 := hW (f c)
      rw [Function.update_eq_self] at h0
      simp only
      linarith
    have hd : HasDerivAt (fun x => q c * ψ x + R + s (t x + T))
        (q c * deriv ψ (f c) + deriv s (t (f c) + T) * deriv t (f c)) (f c) := by
      refine (((hψ _).hasDerivAt.const_mul _).add_const R).add ?_
      exact (hs _).hasDerivAt.comp (f c) ((ht _).hasDerivAt.add_const T)
    have := hloc.hasDerivAt_eq_zero hd
    rw [hT] at this
    exact this
  refine ⟨hfoc, fun i j hij => ?_⟩
  have hμpos : 0 < μ := hs' _
  apply hinc (q i / μ) (q j / μ) (f i) (f j) (div_nonneg (hq0 i) hμpos.le)
    (div_lt_div_of_pos_right hij hμpos)
  · have := hfoc i
    field_simp
    linarith
  · have := hfoc j
    field_simp
    linarith
