-- Prove2me | solution 1 for Young.Hybrid.sum_offPlus_main_shift
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:33:42.340712+00:00
-- url     : https://prove2.me/submissions/289614ee-46cb-4753-97fa-ed573c867e33

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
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
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_e5.hex_a0.Thm_Young_Hybrid_sInfF_eq_add
import Theorems.hex_c9.hex_57.Thm_Young_Hybrid_sum_offPlus_detect
import Mathlib

/-!
# `O₊` = residue part + shifted part (blueprint, Prop. 5.5, Step 8)

Combining character detection (`sum_offPlus_detect`) with the split and shifted `r`-sum
(`sum_r_split`), the `O₊` summand `sInfF g₁ g₂ x y` becomes `mainInfF + shiftInfF`
(`sInfF_eq_add`), for every `g₁, g₂` with `m₂ ≥ 1`. In particular this holds in each term of the
Möbius expansion, so (`sum_offPlus_main_shift`)

`∑_q w(q/Q) qk O₊(qk) = ∑_{g,e} μμ ∑_{x,y} 1[…] mainInfF + ∑_{g,e} μμ ∑_{x,y} 1[…] shiftInfF`.

The residue part carries `w̃^♯(1) P(1) ν_c(1) δ(1)` and no power of `D`; the shifted part carries
`(2D/(k r₀ c Q))^{ε+iy−1}` on the line `Re s = ε`.
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

















end Young.Hybrid



open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **`O₊` = residue part + shifted part**, after the Möbius expansion of the gcds. -/
theorem solution (w : YWeight) {Q T N ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε)
    (hε1 : ε < 1) {k B J : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ)
    (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B)
    (hB : 4 * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) / (k * Q) ≤ B) (hJ : ⌊N⌋₊ * ⌊N⌋₊ ≤ 2 ^ J) :
    ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α =
      (∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
            mainInfF w Q T k B J α g₁ g₂ x y else 0) +
      (∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
            shiftInfF w Q T ε k B J α g₁ g₂ x y else 0) := by
  rw [sum_offPlus_detect w hQ hk α hα hNB]
  simp only [← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun g₁ hg₁ ↦ sum_congr rfl fun g₂ hg₂ ↦ sum_congr rfl fun e₁ _ ↦
    sum_congr rfl fun e₂ _ ↦ ?_
  congr 1
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
  split_ifs with hdiv
  · have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
    have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
    have hm₂ : 0 < mTwo g₁ g₂ x y := by
      obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
      obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
      unfold mTwo
      refine Nat.mul_pos (Nat.div_pos ?_ (Nat.pos_of_ne_zero hg₁0))
        (Nat.div_pos ?_ (Nat.pos_of_ne_zero hg₂0))
      · exact (Nat.le_of_dvd hy1 ((Dvd.intro e₁ rfl).trans hdiv.2.1))
      · exact (Nat.le_of_dvd hx2 ((Dvd.intro e₂ rfl).trans hdiv.2.2.1))
    exact sInfF_eq_add w hQ hε hε1 hk α hB hJ hg₁0 hg₂0 hx hy hm₂
  · ring
