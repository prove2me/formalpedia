-- Prove2me | solution 1 for Young.Hybrid.kernel_eq_fSep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:42.443978+00:00
-- url     : https://prove2.me/submissions/0d9c7738-293b-4c00-b2e2-5872c2e4aed0

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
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
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_98.hex_02.Thm_Young_Hybrid_fSep_ptSep
import Theorems.hex_0f.hex_61.Thm_Young_Hybrid_psiSep_eq_cpow
import Theorems.hex_31.hex_50.Thm_Young_Hybrid_psiSep_eq_zero_of_lt
import Theorems.hex_a4.hex_97.Thm_Young_Hybrid_tsupport_omega0
import Mathlib

/-!
# Separation of the joint weight (blueprint, Lemma 5.2′ applied, Prop. 5.5 Step 8)

In the shifted part of `O₊`, the pair `(u, v)` is coupled, apart from characters and `ŵ`, only
through `ω₀(D/V) D^{s−1}`, `D = m₁ − m₂`. With a second dyadic weight `ω₀(m₂/M)` this is
`V^{s−1} f_s(z)` at the point `z = ptSep(M, V, m₁, m₂)`, where `f_s = fSep ω₀ ω₀ (V/M) s`
(`kernel_eq_fSep`). By Fourier inversion `f_s(z) = ∫ e(⟨w, z⟩) f̂_s(w) dw`, and the phase
`e(⟨w, z⟩)` splits as `c(w) · φ_w(u) · \bar{φ'_w(v)}` with unimodular `φ_w, φ'_w` when
`m₁ = u₁v₂`, `m₂ = v₁u₂` (`fourierChar_inner_ptSep`). So for each `w` the `(u, v)`-sum is a bilinear
form in the twisted coefficients `A_u φ_w(u)` and `A_v φ'_w(v)`, which have the same norms.
-/

open Finset Complex Real MeasureTheory
open scoped FourierTransform

namespace Young.Hybrid















end Young.Hybrid



open Finset Complex Real MeasureTheory
open scoped FourierTransform
open Young
open Young.Hybrid

/-- **The joint weight as a separated weight.** For `m₁, m₂ ≥ 1`, `M = 2^i/2`, `V = 2^j/2` and
`D = m₁ − m₂`: `ω₀(m₂/M) · 1[m₂ < m₁] ω₀(D/V) D^{s−1} = V^{s−1} fSep(ptSep(M, V, m₁, m₂))`. -/
theorem solution (s : ℂ) {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (i j : ℕ) :
    (omega0 (2 * m₂ / 2 ^ i) : ℂ) *
        (if m₂ < m₁ then (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) *
          (((m₁ - m₂ : ℕ) : ℝ) : ℂ) ^ (s - 1) else 0) =
      (((2 : ℝ) ^ j / 2 : ℝ) : ℂ) ^ (s - 1) *
        fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) s
          (ptSep (2 ^ i / 2) (2 ^ j / 2) m₁ m₂) := by
  have hM : (0 : ℝ) < 2 ^ i / 2 := by positivity
  have hV : (0 : ℝ) < 2 ^ j / 2 := by positivity
  have h₁' : (0 : ℝ) < m₁ := by exact_mod_cast h₁
  have h₂' : (0 : ℝ) < m₂ := by exact_mod_cast h₂
  rw [fSep_ptSep omega0 omega0 s hM hV h₁' h₂']
  have e2 : (m₂ : ℝ) / (2 ^ i / 2) = 2 * m₂ / 2 ^ i := by field_simp
  rw [e2]
  split_ifs with hm
  · have hD : ((m₁ - m₂ : ℕ) : ℝ) = (m₁ : ℝ) - m₂ := by rw [Nat.cast_sub hm.le]
    have hD0 : (0 : ℝ) < (m₁ : ℝ) - m₂ := by
      have : (m₂ : ℝ) < m₁ := by exact_mod_cast hm
      linarith
    rw [psiSep_eq_cpow omega0 s (div_pos hD0 hV), hD]
    have e3 : ((m₁ : ℝ) - m₂) / (2 ^ j / 2) = 2 * ((m₁ : ℝ) - m₂) / 2 ^ j := by field_simp
    rw [e3]
    have hsplit : (((m₁ : ℝ) - m₂ : ℝ) : ℂ) ^ (s - 1) =
        (((2 : ℝ) ^ j / 2 : ℝ) : ℂ) ^ (s - 1) *
          (((2 * ((m₁ : ℝ) - m₂) / 2 ^ j) : ℝ) : ℂ) ^ (s - 1) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hV.le (by positivity)]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    rw [hsplit]
    ring
  · have hle : (m₁ : ℝ) - m₂ ≤ 0 := by
      have : (m₁ : ℝ) ≤ m₂ := by exact_mod_cast (not_lt.1 hm)
      linarith
    rw [psiSep_eq_zero_of_lt tsupport_omega0 s (fun h ↦ by
      have := h.1
      rw [le_div_iff₀ hV] at this
      nlinarith)]
    ring
