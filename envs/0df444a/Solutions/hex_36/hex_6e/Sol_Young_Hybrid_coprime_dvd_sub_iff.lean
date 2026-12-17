-- Prove2me | solution 1 for Young.Hybrid.coprime_dvd_sub_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:55.122946+00:00
-- url     : https://prove2.me/submissions/b9a89d7b-3eb5-4626-9596-006f06bce2d9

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

/-- With `u = g m₁`, `v = g m₂` and `(m₁, m₂) = 1`:
`(v, n) = 1 ∧ n ∣ u − v` iff `(g, n) = 1 ∧ n ∣ m₁ − m₂`. Coprimality with `m₂` is automatic. -/
theorem solution {g m₁ m₂ n : ℕ} (h : Nat.Coprime m₁ m₂) :
    (Nat.Coprime (g * m₂) n ∧ (n : ℤ) ∣ ((g * m₁ : ℕ) : ℤ) - (g * m₂ : ℕ)) ↔
      (Nat.Coprime g n ∧ (n : ℤ) ∣ (m₁ : ℤ) - m₂) := by
  have e : ((g * m₁ : ℕ) : ℤ) - (g * m₂ : ℕ) = g * ((m₁ : ℤ) - m₂) := by push_cast; ring
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    have hg : Nat.Coprime g n := Nat.Coprime.coprime_mul_right h1
    refine ⟨hg, ?_⟩
    have : IsCoprime (n : ℤ) g := Nat.isCoprime_iff_coprime.2 hg.symm
    exact this.dvd_of_dvd_mul_left h2
  · rintro ⟨hg, h2⟩
    refine ⟨Nat.Coprime.mul_left hg ?_, dvd_mul_of_dvd_right h2 _⟩
    -- `(m₂, n)` divides `m₂` and `m₁ − m₂`, hence `m₁`, hence `(m₁, m₂) = 1`
    set e := Nat.gcd m₂ n
    have he2 : (e : ℤ) ∣ m₂ := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
    have hen : (e : ℤ) ∣ n := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
    have he1 : (e : ℤ) ∣ m₁ := by
      have := dvd_add (hen.trans h2) he2
      simpa using this
    have : e ∣ Nat.gcd m₁ m₂ :=
      Nat.dvd_gcd (Int.natCast_dvd_natCast.1 he1) (Nat.gcd_dvd_left _ _)
    rw [h] at this
    exact Nat.dvd_one.1 this
