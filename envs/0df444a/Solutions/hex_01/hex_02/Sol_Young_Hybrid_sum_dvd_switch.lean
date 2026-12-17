-- Prove2me | solution 1 for Young.Hybrid.sum_dvd_switch
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:55.73551+00:00
-- url     : https://prove2.me/submissions/4dfbc1e4-6b51-4e6f-96e6-669db10fc56f

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# `S_∞`: orthogonality, the diagonal and the divisor switch (blueprint, Prop. 5.5, Steps 1–4)

`S_∞` is Young's smooth sum over *all* characters `ψ mod qk`. This file carries out the finite,
exact steps of the blueprint's treatment of `S_∞`.

* `wHat w T L = ∫ w(|t|/T) e^{itL} dt` (the paper's `T ŵ(TL)`), with `wHat_neg` (it is
  conjugated by `L ↦ −L`) and `norm_wHat_le` (it is at most `wHat w T 0 = ∫ w(|t|/T) dt`).
* **Step 1** (`smoothSumInf_eq`): by orthogonality,
  `S_∞ = ∑_q w(q/Q) qk ∑_{x, y} 1[(a₂b₁, qk) = 1, a₁b₂ ≡ a₂b₁ (qk)] α_x \bar α_y W(log a₁b₂ − log a₂b₁)`.
  The weight `qk/φ(qk)` cancels `φ(qk)` exactly.
* **Step 3, the diagonal (5.26)** (`smoothSumInf_diag_le`): the terms with `a₁b₂ = a₂b₁` are the
  terms `x = y`, and they contribute at most `(∑_q w(q/Q) qk) W(0) ‖α‖²`, which is `≪ Q²kT ‖α‖²`.
* **Step 4, sign symmetry** (`offDiag_eq_two_re`): the off-diagonal part is `2 Re O₊`, where `O₊`
  keeps the terms with `a₁b₂ > a₂b₁`.
* **The congruence simplifies** (`coprime_dvd_sub_iff`): with `u = g m₁`, `v = g m₂` and
  `(m₁, m₂) = 1`, the condition `(v, n) = 1 ∧ n ∣ u − v` is `(g, n) = 1 ∧ n ∣ m₁ − m₂`.
* **Möbius and the divisor switch** (`sum_moduli_eq_sum_r`): for `D = m₁ − m₂ > 0`, the sum over
  moduli `q` with `(q, g) = 1` and `qk ∣ D` becomes `∑_{d ∣ g} μ(d) ∑_{r : dkr ∣ D}` evaluated at
  `q = D/(kr)`.
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

/-! ### The Fourier weight `W(L) = ∫ w(|t|/T) e^{itL} dt` -/





















/-! ### Step 1: orthogonality -/











/-! ### Steps 3–4: the diagonal and sign symmetry -/



















/-! ### The congruence condition, Möbius detection and the divisor switch -/







/-! ### Assembling the moduli sum for one off-diagonal pair -/











end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

/-- **The divisor switch**: for `D, k ≥ 1`, the moduli `q` with `d ∣ q` and `qk ∣ D` correspond to
the `r` with `dkr ∣ D`, via `q = D/(kr)`. -/
theorem solution {D k d : ℕ} (hD : D ≠ 0) (hk : k ≠ 0) (F : ℕ → ℂ) :
    ∑ q ∈ D.divisors with d ∣ q ∧ q * k ∣ D, F q =
      ∑ r ∈ D.divisors with d * k * r ∣ D, F (D / (k * r)) := by
  refine sum_nbij' (fun q ↦ D / (q * k)) (fun r ↦ D / (k * r)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, Nat.mem_divisors] at hq ⊢
    obtain ⟨⟨-, -⟩, ⟨d', rfl⟩, ⟨r, hr⟩⟩ := hq
    have hqk : d * d' * k ≠ 0 := by rintro h; rw [h, zero_mul] at hr; exact hD hr
    have hD' := hD
    rw [hr] at hD'
    rw [hr, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hqk)]
    exact ⟨⟨Dvd.intro_left _ rfl, hD'⟩, ⟨d', by ring⟩⟩
  · intro r hr
    simp only [mem_filter, Nat.mem_divisors] at hr ⊢
    obtain ⟨⟨-, -⟩, ⟨s, hs⟩⟩ := hr
    have hkr : k * r ≠ 0 := by
      intro h; apply hD; rw [hs, show d * k * r * s = d * s * (k * r) by ring, h, mul_zero]
    have e : D / (k * r) = d * s := by
      rw [hs, show d * k * r * s = (k * r) * (d * s) by ring,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hkr)]
    rw [e]
    refine ⟨⟨⟨k * r, by rw [hs]; ring⟩, hD⟩, ⟨s, rfl⟩, ⟨r, by rw [hs]; ring⟩⟩
  · intro q hq
    simp only [mem_filter, Nat.mem_divisors] at hq
    obtain ⟨⟨-, -⟩, -, ⟨r, hr⟩⟩ := hq
    have hqk : q * k ≠ 0 := by rintro h; rw [h, zero_mul] at hr; exact hD hr
    have hq0 : q ≠ 0 := left_ne_zero_of_mul hqk
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hD hr
    show D / (k * (D / (q * k))) = q
    rw [hr, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hqk),
      show q * k * r = q * (k * r) by ring,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (mul_ne_zero hk hr0))]
  · intro r hr
    simp only [mem_filter, Nat.mem_divisors] at hr
    obtain ⟨⟨-, -⟩, ⟨s, hs⟩⟩ := hr
    have hkr : k * r ≠ 0 := by
      intro h; apply hD; rw [hs, show d * k * r * s = d * s * (k * r) by ring, h, mul_zero]
    have hds : d * s ≠ 0 := by rintro h; apply hD; rw [hs, show d * k * r * s = k * r * (d * s) by
      ring, h, mul_zero]
    show D / (D / (k * r) * k) = r
    rw [hs, show d * k * r * s = (k * r) * (d * s) by ring,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hkr),
      show k * r * (d * s) = (d * s * k) * r by ring,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (mul_ne_zero hds hk))]
  · intro q hq
    simp only [mem_filter, Nat.mem_divisors] at hq
    obtain ⟨⟨-, -⟩, -, ⟨r, hr⟩⟩ := hq
    have hqk : q * k ≠ 0 := by rintro h; rw [h, zero_mul] at hr; exact hD hr
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hD hr
    congr 1
    rw [hr, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hqk),
      show q * k * r = q * (k * r) by ring,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (mul_ne_zero hk hr0))]
