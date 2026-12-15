-- Prove2me | solution 1 for Young.Hybrid.youngBound_all_of_prim
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:45:00.743304+00:00
-- url     : https://prove2.me/submissions/c76a80d6-1b27-460a-8f0c-2f526cfc538e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_e3.hex_b0.Thm_Young_Hybrid_continuous_famG
import Theorems.hex_1f.hex_ce.Thm_Young_Hybrid_integrableOn_dyadic
import Theorems.hex_25.hex_eb.Thm_Young_Hybrid_sum_theta_le
import Theorems.hex_1f.hex_55.Thm_Young_Hybrid_youngSum_eq_famG
import Mathlib

/-!
# From primitive `θ` to all `θ`

Young's Section 5 proves Theorems 1.5 and 1.6 for the norm `Δ_prim` (his (5.7)), where `θ` runs
over the primitive characters mod `k` only. Every `θ` mod `k` is induced by a unique primitive
`θ*` mod some `j ∣ k`, and `λ_{χθ,t}(a, b) = λ_{χθ*,t}(a, b)` when `(ab, k) = 1` and `0` otherwise.
Hence (`youngBound_all_of_prim`)

`Δ(Q, k, T, N) ≤ ∑_{j ∣ k} Δ_prim(Q, j, T, N)`,

and with the divisor bound every bound `H1(e)`, `H2(e)` for `Δ_prim` transfers to `Δ`
(`h1_all_of_prim`, `h2_all_of_prim`). So Theorems 1.5 and 1.6 for `Δ_prim` give Theorem 1.1
(`theorem11_of_prim`).
-/

open Finset MeasureTheory Real

namespace Young.Hybrid



theorem changeLevel_apply_nat {j k : ℕ} (h : j ∣ k) (ψ : DirichletCharacter ℂ j) (n : ℕ) :
    DirichletCharacter.changeLevel h ψ n = if Nat.Coprime n k then ψ n else 0 := by
  split_ifs with hc
  · have hc' : IsCoprime (n : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.2 hc
    have := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := ψ) h hc'
    simpa using this
  · apply MulChar.map_nonunit
    rwa [ZMod.isUnit_iff_coprime]



theorem lam_changeLevel {q j k : ℕ} (h : j ∣ k) (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ j) (t : ℝ) (α : ℕ × ℕ → ℂ) (x : ℕ × ℕ) :
    α x * lam χ (DirichletCharacter.changeLevel h ψ) t x = coprimeCoeff k α x * lam χ ψ t x := by
  unfold coprimeCoeff lam
  rw [changeLevel_apply_nat h, changeLevel_apply_nat h]
  by_cases hc : Nat.Coprime (x.1 * x.2) k
  · rw [if_pos hc, if_pos (Nat.coprime_mul_iff_left.1 hc).1, if_pos (Nat.coprime_mul_iff_left.1 hc).2]
  · rw [if_neg hc]
    have : ¬ Nat.Coprime x.1 k ∨ ¬ Nat.Coprime x.2 k := by
      by_contra h'
      push Not at h'
      exact hc (Nat.coprime_mul_iff_left.2 ⟨h'.1, h'.2⟩)
    rcases this with h1 | h1 <;> simp [h1]



theorem mem_moduli_of_dvd {Q : ℝ} {j k q : ℕ} (h : j ∣ k) (hq : q ∈ moduli Q k) :
    q ∈ moduli Q j := by
  unfold moduli at hq ⊢
  rw [mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.1, Nat.Coprime.coprime_dvd_right h hq.2.2⟩

open scoped Classical in
theorem famG_all_le {Q N : ℝ} {k : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    famG allΘ Q k N α t ≤ ∑ j ∈ k.divisors, famG primΘ Q j N (coprimeCoeff k α) t := by
  unfold famG
  calc _ ≤ ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ j ∈ k.divisors,
        ∑ ψ : DirichletCharacter ℂ j,
          ‖∑ x ∈ pairs N, coprimeCoeff k α x * lamΘ primΘ χ ψ t x‖ ^ 2 := by
        refine sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ ?_
        refine (sum_theta_le hk _ fun _ ↦ sq_nonneg _).trans_eq ?_
        refine sum_congr rfl fun j hj ↦ ?_
        rw [sum_filter]
        refine sum_congr rfl fun ψ _ ↦ ?_
        have hjk : j ∣ k := Nat.dvd_of_mem_divisors hj
        split_ifs with hψ
        · simp only [liftChar, dif_pos hjk, lamΘ, allΘ, primΘ, if_true, if_pos hψ,
            lam_changeLevel hjk, hψ]
        · simp [lamΘ, primΘ, hψ]
    _ = ∑ j ∈ k.divisors, ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∑ ψ : DirichletCharacter ℂ j,
          ‖∑ x ∈ pairs N, coprimeCoeff k α x * lamΘ primΘ χ ψ t x‖ ^ 2 := by
        exact (sum_congr rfl fun q _ ↦ sum_comm).trans sum_comm
    _ ≤ _ := by
        refine sum_le_sum fun j hj ↦ ?_
        refine sum_le_sum_of_subset_of_nonneg
          (fun q hq ↦ mem_moduli_of_dvd (Nat.dvd_of_mem_divisors hj) hq) fun q _ _ ↦ ?_
        positivity

theorem youngSum_all_le {Q T N : ℝ} {k : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ) :
    youngSum allΘ Q k T N α ≤ ∑ j ∈ k.divisors, youngSum primΘ Q j T N (coprimeCoeff k α) := by
  simp only [youngSum_eq_famG]
  rw [← integral_finsetSum _ fun j _ ↦
    integrableOn_dyadic (continuous_famG (Θ := primΘ) Q j N (coprimeCoeff k α)) T]
  exact integral_mono (integrableOn_dyadic (continuous_famG _ _ _ _) T)
    (integrable_finsetSum _ fun j _ ↦ integrableOn_dyadic (continuous_famG _ _ _ _) T)
    fun t ↦ famG_all_le hk α t



/-! ### Transferring `H1` and `H2` -/









end Young.Hybrid



open Finset MeasureTheory Real
open Young
open Young.Hybrid

/-- **`Δ(Q, k, T, N) ≤ ∑_{j ∣ k} Δ_prim(Q, j, T, N)`.** -/
theorem solution {Q T N : ℝ} {k : ℕ} (hk : k ≠ 0) {D : ℕ → ℝ}
    (hD : ∀ j ∈ k.divisors, 0 ≤ D j) (h : ∀ j ∈ k.divisors, YoungBound primΘ Q j T N (D j)) :
    YoungBound allΘ Q k T N (∑ j ∈ k.divisors, D j) := by
  intro α
  have hn : ∑ x ∈ pairs N, ‖coprimeCoeff k α x‖ ^ 2 ≤ ∑ x ∈ pairs N, ‖α x‖ ^ 2 :=
    sum_le_sum fun x _ ↦ by
      unfold coprimeCoeff
      split_ifs
      · exact le_rfl
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
  calc youngSum allΘ Q k T N α
      ≤ ∑ j ∈ k.divisors, youngSum primΘ Q j T N (coprimeCoeff k α) := youngSum_all_le hk α
    _ ≤ ∑ j ∈ k.divisors, D j * ∑ x ∈ pairs N, ‖α x‖ ^ 2 :=
        sum_le_sum fun j hj ↦ (h j hj _).trans (mul_le_mul_of_nonneg_left hn (hD j hj))
    _ = _ := (sum_mul _ _ _).symm
