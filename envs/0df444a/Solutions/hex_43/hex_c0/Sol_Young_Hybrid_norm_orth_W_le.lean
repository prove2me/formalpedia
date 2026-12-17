-- Prove2me | solution 1 for Young.Hybrid.norm_orth_W_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:47.84116+00:00
-- url     : https://prove2.me/submissions/a5784a21-6f97-4e2f-9fdd-daefb13828e1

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
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_6a.hex_9f.Thm_Young_Hybrid_continuous_orthG
import Theorems.hex_43.hex_b8.Thm_Young_Hybrid_norm_orth_bilin_le
import Mathlib

/-!
# The bilinear family bound for a general weight (blueprint, Prop. 5.5 Step 8)

`norm_family_le` handles the weight `w(|t|/T)`. In the shifted part of `S_∞` the separation
variable `τ` moves the weight to `w(|t − τ|/T)`, so here the weight is any continuous, compactly
supported `W ≥ 0`, with `Ŵ(L) = ∫ W(t) e^{itL} dt`. The bound is
`φ(ℓ) |Σ_χ κ_c Σ_{u,v} 1[orth] A_uχ \bar{A'_vχ} Ŵ(L(u, v))| ≤ K ∫ W(t) G(t) dt` with
`G = ½ (famG A + famG A')` (`norm_family_W_le`). The `τ`-average of the right side is then
estimated block by block (`ShiftT`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid



theorem continuous_W_exp {W : ℝ → ℝ} (hW : Continuous W) (L : ℝ) :
    Continuous fun t : ℝ ↦ (W t : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I) :=
  (Complex.continuous_ofReal.comp hW).mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))

theorem integrable_W_exp {W : ℝ → ℝ} (hW : Continuous W) (hWs : HasCompactSupport W) (L : ℝ) :
    Integrable fun t : ℝ ↦ (W t : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I) := by
  refine (continuous_W_exp hW L).integrable_of_hasCompactSupport ?_
  exact (hWs.comp_left Complex.ofReal_zero).mul_right

theorem integrable_W_mul {W G : ℝ → ℝ} (hW : Continuous W) (hWs : HasCompactSupport W)
    (hG : Continuous G) : Integrable fun t ↦ W t * G t :=
  (hW.mul hG).integrable_of_hasCompactSupport hWs.mul_right





end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The `t`-integrated bilinear bound for a general weight.** -/
theorem solution {W : ℝ → ℝ} (hW : Continuous W) (hWs : HasCompactSupport W)
    (hW0 : ∀ t, 0 ≤ W t) {m : ℕ} [NeZero m] (N : ℝ) (A A' : ℕ × ℕ → ℂ) :
    (m.totient : ℝ) * ‖∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then A x * conj (A' y) * wHatW W (logRatio x y) else 0‖ ≤
      ∫ t, W t * ((orthG m N A t + orthG m N A' t) / 2) := by
  set E : ℝ → ℂ := fun t ↦ ∑ x ∈ pairs N, ∑ y ∈ pairs N,
    if orthCond m x y then
      A x * conj (A' y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)
    else 0 with hE
  have hint : ∀ x y : ℕ × ℕ, Integrable fun t : ℝ ↦ (W t : ℂ) *
      (if orthCond m x y then
        A x * conj (A' y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I) else 0) := by
    intro x y
    split_ifs
    · refine ((integrable_W_exp hW hWs (logRatio x y)).const_mul (A x * conj (A' y))).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only; ring
    · simp
  have hS : (∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then A x * conj (A' y) * wHatW W (logRatio x y) else 0) =
      ∫ t, (W t : ℂ) * E t := by
    simp_rw [hE, mul_sum]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint x y]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum _ fun y _ ↦ hint x y]
    refine sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · unfold wHatW
      rw [← integral_const_mul]
      congr 1; ext t; ring
    · simp
  have hG : Continuous fun t ↦ (orthG m N A t + orthG m N A' t) / 2 :=
    ((continuous_orthG m N A).add (continuous_orthG m N A')).div_const 2
  have hφ : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos m)
  have hpt : ∀ t, (m.totient : ℝ) * ‖(W t : ℂ) * E t‖ ≤
      W t * ((orthG m N A t + orthG m N A' t) / 2) := by
    intro t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 t)]
    have := norm_orth_bilin_le (m := m) N t A A'
    calc (m.totient : ℝ) * (W t * ‖E t‖) = W t * ((m.totient : ℝ) * ‖E t‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (hW0 t)
  rw [hS]
  calc (m.totient : ℝ) * ‖∫ t, (W t : ℂ) * E t‖
      ≤ (m.totient : ℝ) * ∫ t, ‖(W t : ℂ) * E t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hφ.le
    _ = ∫ t, (m.totient : ℝ) * ‖(W t : ℂ) * E t‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ t, W t * ((orthG m N A t + orthG m N A' t) / 2) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ by positivity)
          (integrable_W_mul hW hWs hG) (Filter.Eventually.of_forall hpt)
