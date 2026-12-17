-- Prove2me | solution 1 for Young.Hybrid.exists_near_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:19:16.733879+00:00
-- url     : https://prove2.me/submissions/5f8abe2e-a31c-4d1d-83e3-de1d841d139f

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_2b.hex_29.Thm_Young_Hybrid_coprime_level_of
import Theorems.hex_65.hex_28.Thm_Young_Hybrid_exists_family_kernel_bound
import Theorems.hex_c7.hex_15.Thm_Young_Hybrid_sum_allPrim_dyadic
import Mathlib

/-!
# The near pieces of `H_∞` in kernel form (blueprint, Prop. 5.5 Step 8)

Fix `d, j, r₀` (with `r₀` `kg`-smooth), the character `x = (c, χ)` and the `m₂`-range
`ω₀(2m₂/2^i)`. The `(u, v)`-summand of `H_∞` is then
`Σ_S ∏_S f_p(s) · κ(c) · 1[orth] A^S_uχ \bar{A'^S_vχ} ŵ_T(L) fSep(ptSep(M, V, m₁, m₂))` with
`M = 2^i/2`, `V = 2^j/2` and the `c`-weight
`κ(c) = 1[(c, kg) = 1, r₀c ≤ 4·2^j/(kQ)] φ(c)⁻¹ (Qk/2) (2/(kr₀cQ))^{s−1} ν_c(s) V^{s−1}`
(`near_summand_eq`).
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid











open scoped Classical in
theorem kappaInf_ne_zero {Q ε : ℝ} {k g r₀ j : ℕ} {t : ℝ} {c : ℕ}
    (h : kappaInf Q ε k g r₀ j t c ≠ 0) :
    Nat.Coprime c (k * g) ∧ ((r₀ * c : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) := by
  unfold kappaInf at h
  by_contra h'
  exact h (if_neg h')





end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The near piece bound.** With `ℓ = dkr₀`, `M = 2^i/2`, `V = 2^j/2`, `L = min(V/M, 1)`,
`|κ| ≤ K_κ`, `Δ(2^b, ℓ, 2s', N) ≤ D` for all `b` and `s' ≥ max(4T, 2π/L)`, and the separation
bound `Σ_S |∏_S f_p| (‖A^S‖² + ‖A'^S‖²) ≤ K₃ ‖A‖²`, the near piece is at most
`(⌈log₂ M_c⌉ + 1) φ(ℓ)⁻¹ K_κ C (1+|s|)^4 B T L D · K₃ ‖A‖²`. -/
theorem solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 0 < T →
    (∀ x, w.w x ≤ Bw) → ∀ (Q ε : ℝ), 0 < ε → ε ≤ 2 → ∀ (k g d r₀ : ℕ), k ≠ 0 → d ∣ g → g ≠ 0 →
    (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) → 0 < d * k * r₀ →
    ∀ (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i j Mc : ℕ) (t : ℝ), Mc ≤ B₀ →
    (∀ c : ℕ, ((r₀ * c : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) → c ≤ Mc) →
    ∀ Kκ : ℝ, (∀ c, ‖kappaInf Q ε k g r₀ j t c‖ ≤ Kκ) →
    ∀ sb D : ℝ, 0 ≤ D → 4 * T ≤ sb → 2 * Real.pi / min ((2 ^ j / 2) / (2 ^ i / 2)) 1 ≤ sb →
    (∀ b : ℕ, b < Nat.clog 2 Mc + 1 → YoungBound allΘ (2 ^ b) (d * k * r₀) (2 * sb) N D) →
    ∀ K₃ : ℝ, ∑ S ∈ (primeBox (k * g) N).powerset, ‖∏ p ∈ S, sepF (ε + t * I) p‖ *
        ∑ u ∈ pairs N, (‖sepCoeff A (k * g) S (ε + t * I) u‖ ^ 2 +
          ‖sepCoeff' A (k * g) S (ε + t * I) u‖ ^ 2) ≤ K₃ * ∑ u ∈ pairs N, ‖A u‖ ^ 2 →
    ‖∑ S ∈ (primeBox (k * g) N).powerset, (∏ p ∈ S, sepF (ε + t * I) p) *
        ∑ x ∈ allPrim B₀, kappaInf Q ε k g r₀ j t x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
          (if orthCond (d * k * r₀) u v then
            twist (sepCoeff A (k * g) S (ε + t * I)) x u *
              conj (twist (sepCoeff' A (k * g) S (ε + t * I)) x v) * wHat w T (logRatio u v) *
              fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) (ε + t * I)
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)‖ ≤
      (Nat.clog 2 Mc + 1 : ℕ) * (((d * k * r₀).totient : ℝ)⁻¹ * (Kκ * (C * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 *
        Bw * (T * min ((2 ^ j / 2) / (2 ^ i / 2)) 1) * D))) * (K₃ * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by
  obtain ⟨C, hC, hfam⟩ := exists_family_kernel_bound
  refine ⟨C, hC, ?_⟩
  intro w T Bw hT hB Q ε hε hε2 k g d r₀ hk hd hg hsm hℓ A N B₀ i j Mc t hMc hMc' Kκ hκ sb D hD
    hs4 hsc hY K₃ hsep
  set s : ℂ := (ε : ℂ) + t * I with hsdef
  set ℓ := d * k * r₀ with hℓdef
  set L := min ((2 ^ j / 2 : ℝ) / (2 ^ i / 2)) 1 with hL
  have hKκ : 0 ≤ Kκ := (norm_nonneg _).trans (hκ 0)
  have hφ : (0 : ℝ) < ℓ.totient := Nat.cast_pos.2 (Nat.totient_pos.2 hℓ)
  have hL0 : 0 < L := lt_min (by positivity) one_pos
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  set Cst : ℝ := (ℓ.totient : ℝ)⁻¹ * (Kκ * (C * (1 + ‖s‖) ^ 4 * Bw * (T * L) * D)) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  set nb : ℕ := Nat.clog 2 Mc + 1 with hnb
  -- each `S`
  have hS : ∀ S ∈ (primeBox (k * g) N).powerset,
      ‖(∏ p ∈ S, sepF s p) * ∑ x ∈ allPrim B₀, kappaInf Q ε k g r₀ j t x.1 *
        ∑ u ∈ pairs N, ∑ v ∈ pairs N,
          (if orthCond ℓ u v then
            twist (sepCoeff A (k * g) S s) x u * conj (twist (sepCoeff' A (k * g) S s) x v) *
              wHat w T (logRatio u v) * fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) s
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)‖ ≤
        (nb : ℝ) * Cst * (‖∏ p ∈ S, sepF s p‖ * ∑ u ∈ pairs N,
          (‖sepCoeff A (k * g) S s u‖ ^ 2 + ‖sepCoeff' A (k * g) S s u‖ ^ 2)) := by
    intro S _
    rw [norm_mul]
    rw [sum_allPrim_dyadic (ℓ := ℓ) hMc _ fun x hx ↦ by
      have h := kappaInf_ne_zero (left_ne_zero_of_mul hx)
      exact ⟨hMc' x.1 h.2, coprime_level_of h.1 hd hsm⟩]
    have hblock : ∀ b ∈ range nb, ‖∑ x ∈ primFam (2 ^ b) ℓ, kappaInf Q ε k g r₀ j t x.1 *
        ∑ u ∈ pairs N, ∑ v ∈ pairs N,
          (if orthCond ℓ u v then
            twist (sepCoeff A (k * g) S s) x u * conj (twist (sepCoeff' A (k * g) S s) x v) *
              wHat w T (logRatio u v) * fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) s
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)‖ ≤ Cst * ∑ u ∈ pairs N,
            (‖sepCoeff A (k * g) S s u‖ ^ 2 + ‖sepCoeff' A (k * g) S s u‖ ^ 2) := by
      intro b hb'
      have h := hfam w T Bw hT hB ℓ hℓ (2 ^ b) N (kappaInf Q ε k g r₀ j t) Kκ hκ
        (sepCoeff A (k * g) S s) (sepCoeff' A (k * g) S s) s (by simp [hsdef]; linarith)
        (by simp [hsdef]; linarith) (2 ^ i / 2) (2 ^ j / 2) (by positivity) (by positivity) sb D
        hs4 hsc (hY b (mem_range.1 hb'))
      rw [← sum_add_distrib] at h
      set Y := ‖∑ x ∈ primFam (2 ^ b) ℓ, kappaInf Q ε k g r₀ j t x.1 *
        ∑ u ∈ pairs N, ∑ v ∈ pairs N,
          (if orthCond ℓ u v then
            twist (sepCoeff A (k * g) S s) x u * conj (twist (sepCoeff' A (k * g) S s) x v) *
              wHat w T (logRatio u v) * fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) s
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)‖ with hY
      calc Y = (ℓ.totient : ℝ)⁻¹ * ((ℓ.totient : ℝ) * Y) := by field_simp
        _ ≤ (ℓ.totient : ℝ)⁻¹ * (Kκ * (C * (1 + ‖s‖) ^ 4 * Bw * (T * L) *
            (D * ∑ u ∈ pairs N, (‖sepCoeff A (k * g) S s u‖ ^ 2 +
              ‖sepCoeff' A (k * g) S s u‖ ^ 2)))) :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.2 hφ.le)
        _ = _ := by rw [hCst]; ring
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hblock) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hS).trans ?_)
  rw [← mul_sum]
  calc (nb : ℝ) * Cst * ∑ S ∈ (primeBox (k * g) N).powerset, ‖∏ p ∈ S, sepF s p‖ *
        ∑ u ∈ pairs N, (‖sepCoeff A (k * g) S s u‖ ^ 2 + ‖sepCoeff' A (k * g) S s u‖ ^ 2)
      ≤ (nb : ℝ) * Cst * (K₃ * ∑ u ∈ pairs N, ‖A u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsep (by positivity)
    _ = _ := by rw [hCst]
