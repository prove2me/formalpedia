-- Prove2me | solution 1 for Young.Hybrid.youngBound_of_mul_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:50:17.459043+00:00
-- url     : https://prove2.me/submissions/a78fe74a-7da8-4af6-9ce8-c2d5bc4237ce

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_84.hex_f2.Thm_Young_Hybrid_card_primes_dvd_mul_log_le
import Theorems.hex_e3.hex_b0.Thm_Young_Hybrid_continuous_famG
import Theorems.hex_62.hex_eb.Thm_Young_Hybrid_exists_youngBound
import Theorems.hex_2b.hex_ed.Thm_Young_Hybrid_famG_nonneg
import Theorems.hex_1f.hex_ce.Thm_Young_Hybrid_integrableOn_dyadic
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_86.hex_b2.Thm_Young_Hybrid_pointwise_monoN
import Theorems.hex_b0.hex_79.Thm_Young_Hybrid_sum_liftCoeff_prime
import Theorems.hex_3f.hex_e1.Thm_Young_Hybrid_youngBound_youngNorm
import Theorems.hex_58.hex_56.Thm_Young_Hybrid_youngNorm_le_of_self
import Theorems.hex_a0.hex_0f.Thm_Young_Hybrid_youngNorm_nonneg
import Theorems.hex_1f.hex_55.Thm_Young_Hybrid_youngSum_eq_famG
import Mathlib

/-!
# Monotonicity of `Δ` in `N` (Young's Lemma 2.1)

If `Ps` is a set of primes `p ≥ P`, none dividing `k`, with `|Ps| log P ≥ 2 (log Q + 2 log N)`, and
`Δ(Q, k, T, Np) ≤ D` for every `p ∈ Ps`, then `Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime`).

The proof is Young's (after Forti–Viola and Heath-Brown): average over `p ∈ Ps`; the moduli `q`
divisible by `p` and the pairs with `p ∣ ab` are rare and cost at most `Δ(Q, k, T, N)/2`; for the
others, `(a, b) ↦ (pa, b)` maps the pairs of size `N` to pairs of size `Np`, and
`λ(pa, b) = ψ(p) p^{it} λ(a, b)` with `|ψ(p) p^{it}| = 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-! ### Counting prime divisors -/



/-! ### Multiplying `a` by a prime -/















theorem sum_norm_liftCoeff_le {N : ℝ} {p : ℕ} (hp : p.Prime) (γ : ℕ × ℕ → ℂ) :
    ∑ y ∈ pairs (N * p), ‖liftCoeff N p γ y‖ ^ 2 ≤ ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by
  rw [sum_liftCoeff_prime hp γ (fun z _ ↦ ‖z‖ ^ 2) (fun y ↦ by simp)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

/-! ### The argument -/



variable {Θ : ThetaSel}

















theorem sum_norm_divCoeff_le {N P : ℝ} (hP : 1 < P) (Ps : Finset ℕ) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpP : ∀ p ∈ Ps, P ≤ p) (γ : ℕ × ℕ → ℂ) :
    ∑ p ∈ Ps, ∑ x ∈ pairs N, ‖divCoeff p γ x‖ ^ 2 ≤
      Real.log N / Real.log P * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by
  classical
  have hlogP : 0 < Real.log P := Real.log_pos hP
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have e : ∑ p ∈ Ps, ‖divCoeff p γ x‖ ^ 2 = ((Ps.filter (· ∣ x.1 * x.2)).card : ℝ) * ‖γ x‖ ^ 2 := by
    simp only [divCoeff]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨ha, hb, hab⟩ := mem_pairs hx
  have h1 : 1 ≤ x.1 * x.2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [le_div_iff₀ hlogP]
  refine (card_primes_dvd_mul_log_le Ps hprime hP hpP h1).trans ?_
  push_cast
  exact Real.log_le_log (by have : (1:ℝ) ≤ x.1 * x.2 := by exact_mod_cast h1
                            linarith) hab



end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- **Young's Lemma 2.1** (monotonicity in `N`), in the form used by the bootstrap. -/
theorem solution {Q T N P D : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (hP : 1 < P) (Ps : Finset ℕ) (hne : Ps.Nonempty) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpk : ∀ p ∈ Ps, ¬ p ∣ k) (hpP : ∀ p ∈ Ps, P ≤ p)
    (hcard : 2 * (Real.log Q + 2 * Real.log N) ≤ Ps.card * Real.log P) (hD : 0 ≤ D)
    (hb : ∀ p ∈ Ps, YoungBound Θ Q k T (N * p) D) : YoungBound Θ Q k T N (4 * D) := by
  have h0 := exists_youngBound (Θ := Θ) hQ hk hT hN
  set Δ₀ := youngNorm Θ Q k T N with hΔ₀
  have hΔ0 : 0 ≤ Δ₀ := youngNorm_nonneg h0
  have hΔ := youngBound_youngNorm h0
  have key : YoungBound Θ Q k T N (Δ₀ / 2 + 2 * D) := by
    intro γ
    set A := ∑ x ∈ pairs N, ‖γ x‖ ^ 2 with hA
    have hA0 : 0 ≤ A := sum_nonneg fun _ _ ↦ sq_nonneg _
    set S := youngSum Θ Q k T N γ with hS
    have hlogP : 0 < Real.log P := Real.log_pos hP
    have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
    have hc : (1 : ℝ) ≤ Ps.card := by exact_mod_cast hne.card_pos
    -- integrate the pointwise inequality
    have hint : (Ps.card : ℝ) * S ≤ Real.log Q / Real.log P * S +
        ∑ p ∈ Ps, (2 * youngSum Θ Q k T (N * p) (liftCoeff N p γ) +
          2 * youngSum Θ Q k T N (divCoeff p γ)) := by
      classical
      simp only [hS, youngSum_eq_famG]
      rw [← integral_const_mul, ← integral_const_mul]
      have hI : ∀ (M : ℝ) (β : ℕ × ℕ → ℂ), Integrable (famG Θ Q k M β) (volume.restrict (dyadic T)) :=
        fun M β ↦ integrableOn_dyadic (continuous_famG Q k M β) T
      have hsum : ∑ p ∈ Ps, ((2 * ∫ t in dyadic T, famG Θ Q k (N * p) (liftCoeff N p γ) t) +
          2 * ∫ t in dyadic T, famG Θ Q k N (divCoeff p γ) t) =
          ∫ t in dyadic T, ∑ p ∈ Ps, (2 * famG Θ Q k (N * p) (liftCoeff N p γ) t +
            2 * famG Θ Q k N (divCoeff p γ) t) := by
        rw [integral_finsetSum Ps fun p _ ↦ (show Integrable (fun t ↦
          2 * famG Θ Q k (N * p) (liftCoeff N p γ) t + 2 * famG Θ Q k N (divCoeff p γ) t)
            (volume.restrict (dyadic T)) from ((hI _ _).const_mul 2).add ((hI _ _).const_mul 2))]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [integral_add ((hI _ _).const_mul 2) ((hI _ _).const_mul 2), integral_const_mul,
          integral_const_mul]
      have hJ : Integrable (fun t ↦ ∑ p ∈ Ps, (2 * famG Θ Q k (N * p) (liftCoeff N p γ) t +
          2 * famG Θ Q k N (divCoeff p γ) t)) (volume.restrict (dyadic T)) :=
        integrable_finsetSum _ fun p _ ↦ ((hI _ _).const_mul 2).add ((hI _ _).const_mul 2)
      have hK : Integrable (fun t ↦ Real.log Q / Real.log P * famG Θ Q k N γ t)
          (volume.restrict (dyadic T)) := (hI _ _).const_mul _
      rw [hsum, ← integral_add hK hJ]
      refine integral_mono ((hI _ _).const_mul _) (hK.add hJ) fun t ↦ ?_
      exact pointwise_monoN hQ hP Ps hprime hpk hpP γ t
    have hlift : ∀ p ∈ Ps, youngSum Θ Q k T (N * p) (liftCoeff N p γ) ≤ D * A := fun p hp ↦
      (hb p hp _).trans (mul_le_mul_of_nonneg_left (sum_norm_liftCoeff_le (hprime p hp) γ) hD)
    have hdiv : ∑ p ∈ Ps, youngSum Θ Q k T N (divCoeff p γ) ≤
        Δ₀ * (Real.log N / Real.log P * A) := by
      calc ∑ p ∈ Ps, youngSum Θ Q k T N (divCoeff p γ)
          ≤ ∑ p ∈ Ps, Δ₀ * ∑ x ∈ pairs N, ‖divCoeff p γ x‖ ^ 2 := sum_le_sum fun p _ ↦ hΔ _
        _ = Δ₀ * ∑ p ∈ Ps, ∑ x ∈ pairs N, ‖divCoeff p γ x‖ ^ 2 := (mul_sum _ _ _).symm
        _ ≤ Δ₀ * (Real.log N / Real.log P * A) :=
          mul_le_mul_of_nonneg_left (sum_norm_divCoeff_le hP Ps hprime hpP γ) hΔ0
    have hSle : S ≤ Δ₀ * A := hΔ γ
    have hS0 : 0 ≤ S := setIntegral_nonneg_of_ae_restrict
      (Filter.Eventually.of_forall fun t ↦ famG_nonneg Q k N γ t)
    have hR : ∑ p ∈ Ps, (2 * youngSum Θ Q k T (N * p) (liftCoeff N p γ) +
        2 * youngSum Θ Q k T N (divCoeff p γ)) ≤
        2 * (Ps.card * (D * A)) + 2 * (Δ₀ * (Real.log N / Real.log P * A)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have := sum_le_sum hlift
      rw [sum_const, nsmul_eq_mul] at this
      linarith
    have hQS : Real.log Q / Real.log P * S ≤ Real.log Q / Real.log P * (Δ₀ * A) :=
      mul_le_mul_of_nonneg_left hSle (div_nonneg hlogQ hlogP.le)
    -- multiply through by `log P`
    have h3 : (Ps.card * Real.log P) * S ≤
        (Real.log Q + 2 * Real.log N) * (Δ₀ * A) + (Ps.card * Real.log P) * (2 * D * A) := by
      have := hint.trans (add_le_add hQS hR)
      have e1 : Real.log Q / Real.log P * (Δ₀ * A) * Real.log P = Real.log Q * (Δ₀ * A) := by
        field_simp
      have e2 : Δ₀ * (Real.log N / Real.log P * A) * Real.log P = Real.log N * (Δ₀ * A) := by
        field_simp
      have := mul_le_mul_of_nonneg_right this hlogP.le
      nlinarith
    have hcL : 0 < Ps.card * Real.log P := by positivity
    have h4 : (Real.log Q + 2 * Real.log N) * (Δ₀ * A) ≤
        (Ps.card * Real.log P) * (Δ₀ / 2 * A) := by
      have : 0 ≤ Δ₀ * A := mul_nonneg hΔ0 hA0
      nlinarith
    have h5 : (Ps.card * Real.log P) * S ≤ (Ps.card * Real.log P) * ((Δ₀ / 2 + 2 * D) * A) := by
      nlinarith
    exact le_of_mul_le_mul_left h5 hcL
  have := youngNorm_le_of_self h0 (by positivity : 0 ≤ 2 * D) key
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at this
