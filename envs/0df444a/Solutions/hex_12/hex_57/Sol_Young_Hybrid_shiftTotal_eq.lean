-- Prove2me | solution 1 for Young.Hybrid.shiftTotal_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:28:05.475971+00:00
-- url     : https://prove2.me/submissions/356ee8c0-14f7-4465-858b-682a8a974256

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
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_81.hex_02.Thm_Young_Hybrid_differentiableAt_deltaFac
import Theorems.hex_3a.hex_0e.Thm_Young_Hybrid_differentiableAt_nuFac
import Theorems.hex_a5.hex_7e.Thm_Young_Hybrid_integrable_hrShift
import Theorems.hex_68.hex_c2.Thm_Young_Hybrid_integrable_phiLine
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_6c.hex_7d.Thm_Young_Hybrid_norm_lineInf_le
import Mathlib

/-!
# The shifted part of `O₊` as one line integral (blueprint, Prop. 5.5, Step 8)

On `s = ε + iy` the shifted integrand of one `(r₀, χ*)` term is `Φ(y) L(y)` with
`Φ(y) = w̃^♯(s) ζ(s) P(s)` (`phiLine (wDual w)`) and the bounded factor
`L(y) = X^{s−1} ν_c(s) δ_{KM}(s)` (`lineInf`). Pulling the finite sums inside, the whole shifted part
of `O₊` is `(1/2π) ∫ Φ(y) H_∞(y) dy` (`shiftTotal_eq`), where `H_∞(y)` is a finite sum. Its bound,
uniform in `y` up to a power of `1 + |y|`, is the content of the remaining steps.
-/

open Finset ArithmeticFunction Complex MeasureTheory
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid





theorem continuous_lineInf {ε : ℝ} (hε : 0 < ε) {X : ℝ} (hX : 0 < X) (c d : ℕ) :
    Continuous (lineInf X ε c d) := by
  have hl : Continuous fun y : ℝ ↦ (ε : ℂ) + y * I := by fun_prop
  have hre : ∀ y : ℝ, 0 < ((ε : ℂ) + y * I).re := fun y ↦ by simpa using hε
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  unfold lineInf
  refine ((Continuous.const_cpow (hl.sub continuous_const) (Or.inl ?_)).continuousAt.mul ?_).mul ?_
  · exact_mod_cast hX.ne'
  · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
      (differentiableAt_nuFac c (hre y)).continuousAt hl.continuousAt
  · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
      (differentiableAt_deltaFac c d (hre y)).continuousAt hl.continuousAt

theorem integrable_phiLine_mul_lineInf (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {X : ℝ} (hX : 0 < X) {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) :
    Integrable fun y ↦ phiLine (wDual w) ε y * lineInf X ε c d y := by
  obtain ⟨K, -, hK⟩ := norm_lineInf_le hε
  exact (integrable_phiLine (wDual w) hε hε1).mul_bdd
    (continuous_lineInf hε hX c d).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ hK X hX c d hc hd y)

/-! ### Finite sums through the integral -/

theorem integrable_mul_sum {ι : Type*} (Φ : ℝ → ℂ) (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Integrable fun t ↦ Φ t * f i t) :
    Integrable fun t ↦ Φ t * ∑ i ∈ s, f i t := by
  simp_rw [mul_sum]
  exact integrable_finsetSum s h

theorem integral_mul_sum {ι : Type*} (Φ : ℝ → ℂ) (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Integrable fun t ↦ Φ t * f i t) :
    ∫ t, Φ t * ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t, Φ t * f i t := by
  simp_rw [mul_sum]
  exact integral_finsetSum s h

theorem integrable_mul_const_mul (Φ f : ℝ → ℂ) (a : ℂ) (h : Integrable fun t ↦ Φ t * f t) :
    Integrable fun t ↦ Φ t * (a * f t) := by
  have := h.const_mul a
  refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only; ring

theorem integral_mul_const_mul (Φ f : ℝ → ℂ) (a : ℂ) :
    ∫ t, Φ t * (a * f t) = a * ∫ t, Φ t * f t := by
  rw [← integral_const_mul]
  congr 1; funext t; ring

theorem integrable_mul_ite (Φ f : ℝ → ℂ) (P : Prop) [Decidable P]
    (h : P → Integrable fun t ↦ Φ t * f t) :
    Integrable fun t ↦ Φ t * (if P then f t else 0) := by
  split_ifs with hP
  · exact h hP
  · simp

theorem integral_mul_ite (Φ f : ℝ → ℂ) (P : Prop) [Decidable P] :
    ∫ t, Φ t * (if P then f t else 0) = if P then ∫ t, Φ t * f t else 0 := by
  split_ifs <;> simp

/-! ### The `r`-sum, the `O₊` summand and the total -/





open scoped Classical in
theorem rShift_eq (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k g d B J m₁ m₂ : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) (hm : m₂ < m₁) (hm₂ : 0 < m₂) :
    rShift w Q ε k g d B J m₁ m₂ =
      1 / (2 * Real.pi) * ∫ y, phiLine (wDual w) ε y * hrShift Q ε k g d B J m₁ m₂ y := by
  unfold hrShift rShift
  have hD : (0 : ℝ) < ((m₁ - m₂ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hdM : k * g * (m₁ * m₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hk hg) (mul_ne_zero (by omega) (by omega))
  have hint : ∀ r₀ ∈ Icc 1 B, ∀ x ∈ allPrim B, Integrable fun y ↦ phiLine (wDual w) ε y *
      lineInf (2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1 (k * g * (m₁ * m₂)) y := by
    intro r₀ hr₀ x hx
    have hr₀0 : r₀ ≠ 0 := by have := (mem_Icc.1 hr₀).1; omega
    have hx0 : x.1 ≠ 0 := by have := (mem_allPrim.1 hx).1.1; omega
    have hr₀' : (0 : ℝ) < r₀ := by exact_mod_cast Nat.pos_of_ne_zero hr₀0
    have hx' : (0 : ℝ) < x.1 := by exact_mod_cast Nat.pos_of_ne_zero hx0
    exact integrable_phiLine_mul_lineInf w hε hε1 (by positivity) hx0 hdM
  rw [integral_mul_sum _ _ _ fun j _ ↦ integrable_mul_sum _ _ _ fun r₀ hr₀ ↦
    integrable_mul_sum _ _ _ fun x hx ↦ integrable_mul_ite _ _ _ fun _ ↦
      integrable_mul_const_mul _ _ _ (hint r₀ hr₀ x hx), mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_sum _ _ _ fun r₀ hr₀ ↦ integrable_mul_sum _ _ _ fun x hx ↦
    integrable_mul_ite _ _ _ fun _ ↦ integrable_mul_const_mul _ _ _ (hint r₀ hr₀ x hx), mul_sum]
  refine sum_congr rfl fun r₀ hr₀ ↦ ?_
  rw [integral_mul_sum _ _ _ fun x hx ↦ integrable_mul_ite _ _ _ fun _ ↦
    integrable_mul_const_mul _ _ _ (hint r₀ hr₀ x hx), mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_mul_ite]
  split_ifs
  · rw [integral_mul_const_mul]
    have e : (∫ y : ℝ, mellinW (wDual w) (ε + y * I) *
        ((2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q)) : ℝ) : ℂ) ^ (ε + y * I - 1) *
        zCont x.1 (k * g * (m₁ * m₂)) (ε + y * I)) = ∫ y, phiLine (wDual w) ε y *
          lineInf (2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1
            (k * g * (m₁ * m₂)) y := by
      congr 1; funext y
      simp only [phiLine, lineInf, zCont]
      ring
    rw [e]
    ring
  · ring



open scoped Classical in
theorem integrable_hInfF (w : YWeight) {Q T ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k B J : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ) {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    {x y : ℕ × ℕ} (hm₂ : 0 < mTwo g₁ g₂ x y) :
    Integrable fun t ↦ phiLine (wDual w) ε t * hInfF w Q T ε k B J α g₁ g₂ x y t := by
  unfold hInfF
  refine integrable_mul_ite _ _ _ fun hm ↦ integrable_mul_const_mul _ _ _ ?_
  exact integrable_mul_sum _ _ _ fun d _ ↦ integrable_mul_const_mul _ _ _
    (integrable_hrShift w hQ hε hε1 hk (mul_ne_zero hg₁ hg₂) hm hm₂)

open scoped Classical in
theorem shiftInfF_eq (w : YWeight) {Q T ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k B J : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ) {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    {x y : ℕ × ℕ} (hm₂ : 0 < mTwo g₁ g₂ x y) :
    shiftInfF w Q T ε k B J α g₁ g₂ x y =
      1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) ε t * hInfF w Q T ε k B J α g₁ g₂ x y t := by
  unfold shiftInfF hInfF
  rw [integral_mul_ite]
  split_ifs with hm
  · rw [integral_mul_const_mul, integral_mul_sum _ _ _ fun d _ ↦ integrable_mul_const_mul _ _ _
      (integrable_hrShift w hQ hε hε1 hk (mul_ne_zero hg₁ hg₂) hm hm₂), mul_sum, mul_sum,
      mul_sum]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [integral_mul_const_mul, rShift_eq w hQ hε hε1 hk (mul_ne_zero hg₁ hg₂) hm hm₂]
    ring
  · ring



theorem mTwo_pos_of_dvd {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N)
    {g₁ g₂ e₁ e₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (h₁ : g₁ * e₁ ∣ y.1) (h₂ : g₂ * e₂ ∣ x.2) :
    0 < mTwo g₁ g₂ x y := by
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  unfold mTwo
  exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hy1 ((Dvd.intro e₁ rfl).trans h₁))
    (Nat.pos_of_ne_zero hg₁)) (Nat.div_pos (Nat.le_of_dvd hx2 ((Dvd.intro e₂ rfl).trans h₂))
    (Nat.pos_of_ne_zero hg₂))



end Young.Hybrid



open Finset ArithmeticFunction Complex MeasureTheory
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The shifted part of `O₊` as one line integral**: it equals `(1/2π) ∫ Φ(y) H_∞(y) dy`. -/
theorem solution (w : YWeight) {Q T N ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k B J : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ) :
    (∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
            shiftInfF w Q T ε k B J α g₁ g₂ x y else 0) =
      1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) ε t * hTot w Q T N ε k B J α t := by
  have hint : ∀ g₁ ∈ Icc 1 ⌊N⌋₊, ∀ g₂ ∈ Icc 1 ⌊N⌋₊, ∀ e₁ e₂ : ℕ, ∀ x ∈ pairs N, ∀ y ∈ pairs N,
      Integrable fun t ↦ phiLine (wDual w) ε t *
        (if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
          hInfF w Q T ε k B J α g₁ g₂ x y t else 0) := by
    intro g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy
    refine integrable_mul_ite _ _ _ fun h ↦ ?_
    have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
    have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
    exact integrable_hInfF w hQ hε hε1 hk α hg₁0 hg₂0
      (mTwo_pos_of_dvd hx hy hg₁0 hg₂0 h.2.1 h.2.2.1)
  unfold hTot
  rw [integral_mul_sum _ _ _ fun g₁ hg₁ ↦ integrable_mul_sum _ _ _ fun g₂ hg₂ ↦
    integrable_mul_sum _ _ _ fun e₁ _ ↦ integrable_mul_sum _ _ _ fun e₂ _ ↦
      integrable_mul_const_mul _ _ _ (integrable_mul_sum _ _ _ fun x hx ↦
        integrable_mul_sum _ _ _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy), mul_sum]
  refine sum_congr rfl fun g₁ hg₁ ↦ ?_
  rw [integral_mul_sum _ _ _ fun g₂ hg₂ ↦
    integrable_mul_sum _ _ _ fun e₁ _ ↦ integrable_mul_sum _ _ _ fun e₂ _ ↦
      integrable_mul_const_mul _ _ _ (integrable_mul_sum _ _ _ fun x hx ↦
        integrable_mul_sum _ _ _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy), mul_sum]
  refine sum_congr rfl fun g₂ hg₂ ↦ ?_
  rw [integral_mul_sum _ _ _ fun e₁ _ ↦ integrable_mul_sum _ _ _ fun e₂ _ ↦
      integrable_mul_const_mul _ _ _ (integrable_mul_sum _ _ _ fun x hx ↦
        integrable_mul_sum _ _ _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy), mul_sum]
  refine sum_congr rfl fun e₁ _ ↦ ?_
  rw [integral_mul_sum _ _ _ fun e₂ _ ↦
      integrable_mul_const_mul _ _ _ (integrable_mul_sum _ _ _ fun x hx ↦
        integrable_mul_sum _ _ _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy), mul_sum]
  refine sum_congr rfl fun e₂ _ ↦ ?_
  rw [integral_mul_const_mul, integral_mul_sum _ _ _ fun x hx ↦
    integrable_mul_sum _ _ _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy]
  simp only [mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [integral_finsetSum _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy]
  simp only [mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [integral_mul_ite]
  split_ifs with h
  · have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
    have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
    rw [shiftInfF_eq w hQ hε hε1 hk α hg₁0 hg₂0 (mTwo_pos_of_dvd hx hy hg₁0 hg₂0 h.2.1 h.2.2.1)]
    ring
  · ring
