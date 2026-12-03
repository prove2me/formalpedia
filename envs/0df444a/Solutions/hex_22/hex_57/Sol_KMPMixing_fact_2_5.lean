-- Prove2me | solution 1 for KMPMixing.fact_2_5
-- status  : ACCEPTED   (prove)
-- author  : @SuperCat
-- created : 2026-12-02T19:53:52.939149+00:00
-- url     : https://prove2.me/submissions/195d7f9c-ba66-4bb8-9c1b-6cfa197e3bd3

import Theorems.hex_51.hex_15.Thm_MarkovMixing_dist_le_distPairs
import Theorems.hex_09.hex_65.Thm_MarkovMixing_distPairs_submultiplicative
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open MarkovMixing


private theorem distPairs_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Matrix V V ℝ) (hM : IsStochastic M) (r : ℕ) : 0 ≤ distPairs M r ∧ distPairs M r ≤ 1 := by
  have hMr : IsStochastic (M ^ r) := Matrix.mem_rowStochastic_iff_sum.mp
    ((Matrix.rowStochastic ℝ V).pow_mem (Matrix.mem_rowStochastic_iff_sum.mpr hM) r)
  have mass (x : V) (A : Finset V) :
      0 ≤ ∑ y ∈ A, (M ^ r) x y ∧ ∑ y ∈ A, (M ^ r) x y ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun y _ => hMr.1 x y), ?_⟩
    exact (Finset.sum_le_univ_sum_of_nonneg (hMr.1 x)).trans_eq (hMr.2 x)
  constructor
  · exact Real.iSup_nonneg fun p => Real.iSup_nonneg fun A => abs_nonneg _
  · apply ciSup_le
    intro p
    apply ciSup_le
    intro A
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (mass p.2 A).1).trans (mass p.1 A).2,
       (sub_le_self _ (mass p.1 A).1).trans (mass p.2 A).2⟩

/-- **Fact 2.5** (arXiv:2609.38044, p.12 (PDF p.14); [LP17, Lemmas 4.10 and 4.11]). Let `M` be the
transition matrix of a Markov chain on a finite state space `Ω` with stationary distribution `π`.
If `δ(ℓ) ≤ ε` for some positive integer `ℓ` and `0 < ε < 1/2`, then for every integer `k ≥ 0`,
`δ(k) ≤ (2ε)^{⌊k/ℓ⌋}`.

**Formalization Note** `δ(k) = max_x ‖M^k(x, ·) − π‖_TV` is `MarkovMixing.distStationary`;
`⌊k/ℓ⌋` is natural-number division. The state space is any finite type; it is nonempty because
`π` is a distribution. -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : IsStochastic M) (π : V → ℝ) (hπ : IsStationary M π)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hδ : distStationary M π ℓ ≤ ε) (k : ℕ) :
    distStationary M π k ≤ (2 * ε) ^ (k / ℓ) := by
  classical
  haveI : Nonempty V := by
    by_contra h
    letI : IsEmpty V := not_nonempty_iff.mp h
    have hmass := hπ.1.2
    simpa using hmass
  have hblock : distPairs M ℓ ≤ 2 * ε :=
    ((dist_le_distPairs M hM π hπ ℓ).2).trans (mul_le_mul_of_nonneg_left hδ (by norm_num))
  have blocks (r n : ℕ) : distPairs M (r + ℓ * n) ≤ (2 * ε) ^ n := by
    induction n with
    | zero => simpa using (distPairs_bounds M hM r).2
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ]
      exact (distPairs_submultiplicative M hM (r + ℓ * n) ℓ).trans
        (mul_le_mul ih hblock (distPairs_bounds M hM ℓ).1 (pow_nonneg (by positivity) _))
  exact ((dist_le_distPairs M hM π hπ k).1).trans
    (by simpa only [Nat.mod_add_div] using blocks (k % ℓ) (k / ℓ))
