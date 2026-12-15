-- Prove2me | solution 1 for Young.Hybrid.sum_pairs_eq_sum_sum_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:39.984193+00:00
-- url     : https://prove2.me/submissions/1de2e561-4226-4920-8c49-8332a6efdd40

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_89.hex_80.Thm_Young_Hybrid_sum_pairs_eq_sum_sum
import Mathlib

/-!
# Young's trivial bound (1.5)

`Δ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)` (`trivial_bound`).

Split the pairs `(a, b)` according to `b ≤ √N` or `b > √N` (then `a < √N`). In the first part,
`∑_{a,b} α_{a,b} λ(a, b) = ∑_{b ≤ √N} \bar{ψ(b)} b^{−it} ∑_{a ≤ N/b} α_{a,b} ψ(a) a^{it}`; Cauchy–Schwarz
with weights `1/b`, `b` and the hybrid large sieve (`hybridLargeSieve`) for each inner sum, of
length `N/b`, give `(∑_{b ≤ √N} 1/b) ∑_b b (Q²kT + N/b) ∑_a |α_{a,b}|²`. The second part is the same
with `a` and `b` exchanged (and `α` conjugated).
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {Q k : ℕ}













/-! ### The pointwise split -/





















/-! ### The trivial bound -/













end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem solution {β : Type*} [AddCommMonoid β] (P : Finset (ℕ × ℕ)) (B : ℕ)
    (L : ℕ → ℕ) (hP : ∀ p ∈ P, (1 ≤ p.2 ∧ p.2 ≤ L p.1) ∧ (1 ≤ p.1 ∧ p.1 ≤ B))
    (f : ℕ × ℕ → β) :
    ∑ p ∈ P, f p = ∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 (L a), if (a, b) ∈ P then f (a, b) else 0 := by
  classical
  have h := sum_pairs_eq_sum_sum (P.map (Equiv.prodComm ℕ ℕ).toEmbedding) B L
    (fun p hp ↦ by
      obtain ⟨p', hp', rfl⟩ := mem_map.1 hp
      exact hP p' hp') (fun p ↦ f p.swap)
  rw [sum_map] at h
  simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_swap] at h
  rw [h]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have : (b, a) ∈ P.map (Equiv.prodComm ℕ ℕ).toEmbedding ↔ (a, b) ∈ P := by
    simp [Equiv.prodComm_apply]
  simp only [this, Prod.swap_prod_mk]
