-- Prove2me | solution 1 for DiazModulus.dalag_prop_12_4
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-11-30T06:48:36.139223+00:00
-- url     : https://prove2.me/submissions/79822c70-8ee7-4064-95ef-a2b82fff4f03

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_09.hex_e6.Thm_DiazModulus_dalag_prop_12_4_step

open Complex ComplexConjugate

/-! # DALAG Proposition 12.4

Let `x₁, …, xₙ ∈ K` be linearly independent over `k` and `ℰ_m = k x₁ + ⋯ + k x_m`. Every matrix `M` over `ℰₙ` is
`k`-equivalent to a block matrix with `n + 1` row blocks and `n + 1` column blocks, the diagonal blocks `1, …, n`
square of sizes `r₁, …, rₙ ≥ 0` and the last diagonal block zero; the diagonal entries of the `i`-th square block lie in
`ℰ_{n−i+1}` and not in `ℰ_{n−i}`, its other entries lie in `ℰ_{n−i}`, and for `i < j ≤ n + 1` the entries of the
blocks `(i, j)` and `(j, i)` lie in `ℰ_{n−i}`.

The blocks are written with a level function: rows and columns of `P M Q` are numbered from `0`, and `β p` is the
`0`-based index of the block containing row and column `p`, so `r_i` is the number of `p` with `β p = i − 1`.
Monotone `β` with values at most `n`, and `β p < n` only for `p` below both sizes, give the same cut points on rows
and columns. The diagonal clause says that a diagonal entry of level `b < n` lies in `ℰ_{n−b}` and not in
`ℰ_{n−b−1}`. The other clause puts every other entry in `ℰ_{n−1−min}`, `min` the smaller of the two levels; with
truncated subtraction it covers the other entries of the square blocks, the off-diagonal blocks, and the zero
corner (both levels `n`, so the entries lie in `ℰ₀ = 0`).

Induction on `n`. For `n = 0`, `ℰ₀ = 0`, so `M = 0`, and `β = 0`, `P = Q = 1` do. For the step, linear independence
puts `x_{n+1}` outside `ℰₙ`, and the induction step (the printed proof: split off the coefficient of `x_{n+1}`,
normalise it, and apply the hypothesis to the remaining corner) gives the block form for `n + 1`. -/

open DiazModulus in
theorem solution {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ} (x : Fin n → K)
    (hx : LinearIndependent k x) {s t : ℕ} (M : Matrix (Fin s) (Fin t) K)
    (hM : ∀ i j, M i j ∈ Submodule.span k (Set.range x)) :
    ∃ (β : ℕ → ℕ) (P : Matrix (Fin s) (Fin s) k) (Q : Matrix (Fin t) (Fin t) k),
      Monotone β ∧ (∀ p, β p ≤ n) ∧ (∀ p, β p < n → p < s ∧ p < t) ∧
      IsUnit P.det ∧ IsUnit Q.det ∧
      ∀ (i : Fin s) (j : Fin t),
        (i.val = j.val → β i.val < n →
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j ∈
            Submodule.span k (x '' {l | l.val < n - β i.val}) ∧
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j ∉
            Submodule.span k (x '' {l | l.val < n - β i.val - 1})) ∧
        (¬ (i.val = j.val ∧ β i.val < n) →
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j ∈
            Submodule.span k (x '' {l | l.val < n - 1 - min (β i.val) (β j.val)})) := by
  induction n generalizing s t with
  | zero =>
    have hM0 : M = 0 := by
      ext i j
      have := hM i j
      rwa [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at this
    subst hM0
    refine ⟨fun _ => 0, 1, 1, monotone_const, fun _ => le_rfl, fun p hp => absurd hp (lt_irrefl 0),
      by simp, by simp, fun i j => ⟨fun _ h => absurd h (lt_irrefl 0), fun _ => ?_⟩⟩
    simp
  | succ n ih =>
    have hlast : x (Fin.last n) ∉ Submodule.span k (Set.range (x ∘ Fin.castSucc)) := by
      have h := hx.notMem_span_image (s := Set.range Fin.castSucc) (x := Fin.last n)
        (by simp)
      rwa [← Set.range_comp] at h
    exact DiazModulus.dalag_prop_12_4_step x hlast (fun s t D hD =>
      ih (x ∘ Fin.castSucc) (hx.comp _ (Fin.castSucc_injective n)) D hD) M hM

