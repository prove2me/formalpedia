-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-28T15:28:31.184374+00:00
-- url     : https://prove2.me/submissions/96c9e21a-a057-45c8-8abb-e34893a24c4d

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Theorems.hex_e9.hex_23.Thm_SampQueryLB_WarmSLC_proposition_4_2
import Theorems.hex_b8.hex_c2.Thm_SampQueryLB_WarmSLC_lemma_6_2
import Theorems.hex_91.hex_2a.Thm_SampQueryLB_WarmSLC_lemma_6_3
import Theorems.hex_65.hex_09.Thm_SampQueryLB_WarmSLC_lemma_7_1

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Mass.Base
  P2M.SampQueryLB.Gauss.Split
  P2M.SampQueryLB.Gauss.OneDim
  P2M.SampQueryLB.Mass.Shift
  P2M.SampQueryLB.Tensor.Telescope
  P2M.SampQueryLB.Tensor.Slots
  P2M.SampQueryLB.Tensor.Levels
  P2M.SampQueryLB.Tensor.Cutoff
  P2M.SampQueryLB.Tensor.Feat
  P2M.SampQueryLB.Family.Smooth
  P2M.SampQueryLB.Params
  P2M.SampQueryLB.Beta
  P2M.SampQueryLB.Gate.Cuts
  P2M.SampQueryLB.Degs
  P2M.SampQueryLB.Gate.Smooth
  P2M.SampQueryLB.Gate.Prefix
  P2M.SampQueryLB.Mass.Reflect
  P2M.SampQueryLB.Gauss.Tails
  P2M.SampQueryLB.Gauss.Linear
  P2M.SampQueryLB.Lemma45
  P2M.SampQueryLB.Prop42.Arith
  P2M.SampQueryLB.Prop42.Line
  P2M.SampQueryLB.Prop42.Consts
  P2M.SampQueryLB.Mass.Good
  P2M.SampQueryLB.Mass.Meas
  P2M.SampQueryLB.Mass.Rot
  P2M.SampQueryLB.Mass.Target
  P2M.SampQueryLB.Warm.Compare
  P2M.SampQueryLB.Warm.Run
  P2M.SampQueryLB.Warm.HardRun
  P2M.SampQueryLB.Warm.Reference
  P2M.SampQueryLB.Warm.Experiment
  P2M.SampQueryLB.Chosen
  P2M.SampQueryLB.Lemma72
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.Mass.Base ====================

section

/-!
# The base Gaussian `γ_n` and the shell

Zhou, Suzuki, arXiv:2611.05813, §6.2, (53) (p. 51): under `γ_n = N(0, (2/3) I_{d_n})` every block
has norm in `[0.75 √n, 0.9 √n]` outside an event of exponentially small probability.

The measure `γ_n` is the Gibbs measure of `B(x) = (3/4)‖x‖²`. Integrals of
`exp(−Σ_k c_k x_k²)` factor over the coordinates, which gives the normalizing constant and the
exponential moments `E exp(s ‖x_j‖²) = ((3/4)/(3/4 − s))^{n/2}` for `s < 3/4`. Markov's inequality
with `s = ±1/8` gives the two tails with the rate `e^{-n/1000}` (the source states `e^{-n/150}`,
with the optimal `s`; any exponential rate suffices for Lemma 6.2).
-/

open MeasureTheory
open scoped ENNReal

namespace SampQueryLB.Dev.Mass

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

lemma continuous_coord {d : ℕ} (k : Fin d) : Continuous fun x : Point d => x k :=
  (EuclideanSpace.proj k : Point d →L[ℝ] ℝ).continuous

/-- `∫ exp(−Σ_k c_k x_k²) dx = Π_k √(π / c_k)`. -/
lemma lintegral_exp_neg_weighted {d : ℕ} (cc : Fin d → ℝ) (hc : ∀ k, 0 < cc k) :
    ∫⁻ x : Point d, ENNReal.ofReal (Real.exp (-∑ k, cc k * x k ^ 2)) =
      ENNReal.ofReal (∏ k, Real.sqrt (Real.pi / cc k)) := by
  have hcont : Continuous fun x : Point d => ∑ k, cc k * x k ^ 2 :=
    continuous_finset_sum _ fun k _ => continuous_const.mul ((continuous_coord k).pow 2)
  have hmeas : Measurable fun x : Point d =>
      ENNReal.ofReal (Real.exp (-∑ k, cc k * x k ^ 2)) :=
    (Real.continuous_exp.comp hcont.neg).measurable.ennreal_ofReal
  have h1 := (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp hmeas
  refine h1.symm.trans ?_
  have h2 : ∀ y : Fin d → ℝ, Real.exp (-∑ k, cc k * (WithLp.toLp 2 y : Point d) k ^ 2) =
      ∏ k, Real.exp (-(cc k) * y k ^ 2) := by
    intro y
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by
      show -(cc k * y k ^ 2) = -(cc k) * y k ^ 2
      ring
  simp only [h2]
  have hint : ∀ k : Fin d,
      Integrable (fun t : ℝ => Real.exp (-(cc k) * t ^ 2)) (volume : Measure ℝ) :=
    fun k => integrable_exp_neg_mul_sq (hc k)
  have h3 := ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ)) hint)
    (ae_of_all _ fun y => Finset.prod_nonneg fun k _ => (Real.exp_pos _).le)
  have h4 := integral_fintype_prod_eq_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
    (fun (k : Fin d) (t : ℝ) => Real.exp (-(cc k) * t ^ 2))
  have h5 : ∏ k : Fin d, ∫ t : ℝ, Real.exp (-(cc k) * t ^ 2) =
      ∏ k : Fin d, Real.sqrt (Real.pi / cc k) :=
    Finset.prod_congr rfl fun k _ => integral_gaussian (cc k)
  rw [← h5, ← h4]
  exact h3.symm

/-- The normalizing constant of `γ`. -/
lemma partition_Bq (d : ℕ) :
    partition (Bq (d := d)) = ENNReal.ofReal (∏ _k : Fin d, Real.sqrt (Real.pi / (3 / 4))) := by
  have h : ∀ x : Point d, -(3 / 4 * ‖x‖ ^ 2) = -∑ k : Fin d, (3 / 4 : ℝ) * x k ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  unfold partition gibbsDensity Bq
  simp only [h]
  exact lintegral_exp_neg_weighted (fun _ => 3 / 4) (fun _ => by norm_num)

lemma prod_sqrt_pos (d : ℕ) : 0 < ∏ _k : Fin d, Real.sqrt (Real.pi / (3 / 4)) :=
  Finset.prod_pos fun _ _ => Real.sqrt_pos.2 (by positivity)

variable {n : ℕ}

lemma isProbabilityMeasure_gammaN (n : ℕ) : IsProbabilityMeasure (gammaN n) := by
  constructor
  have hZ : ∫⁻ x, gibbsDensity (Bq (d := dn n)) x = partition (Bq (d := dn n)) := rfl
  unfold gammaN gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul, hZ, partition_Bq]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (prod_sqrt_pos _)).ne' ENNReal.ofReal_ne_top

/-! ## Blocks in coordinates -/

/-- The block containing a coordinate. -/
noncomputable def blockOf (k : Fin (dn n)) : Lvl n :=
  ((finProdFinEquiv (m := hh n + 1) (n := n)).symm k).1

lemma norm_blk_sq (x : Point (dn n)) (j : Lvl n) :
    ‖blk x j‖ ^ 2 = ∑ k : Fin (dn n), (if blockOf k = j then (1 : ℝ) else 0) * x k ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 : ∑ a : Fin n, (blk x j) a ^ 2 = ∑ a : Fin n, x (finProdFinEquiv (j, a)) ^ 2 := rfl
  have h2 : ∑ k : Fin (dn n), (if blockOf k = j then (1 : ℝ) else 0) * x k ^ 2 =
      ∑ q : Lvl n × Fin n, (if q.1 = j then (1 : ℝ) else 0) * x (finProdFinEquiv q) ^ 2 := by
    refine (Fintype.sum_equiv (finProdFinEquiv (m := hh n + 1) (n := n)) _ _ fun q => ?_).symm
    show _ = (if blockOf (finProdFinEquiv q) = j then (1 : ℝ) else 0) *
      x (finProdFinEquiv q) ^ 2
    unfold blockOf
    rw [Equiv.symm_apply_apply]
  rw [h1, h2, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma prod_block (j : Lvl n) (ρ : ℝ) :
    ∏ k : Fin (dn n), (if blockOf k = j then ρ else 1) = ρ ^ n := by
  have h2 : ∏ k : Fin (dn n), (if blockOf k = j then ρ else 1) =
      ∏ q : Lvl n × Fin n, (if q.1 = j then ρ else 1) := by
    refine (Fintype.prod_equiv (finProdFinEquiv (m := hh n + 1) (n := n)) _ _ fun q => ?_).symm
    show _ = (if blockOf (finProdFinEquiv q) = j then ρ else 1)
    unfold blockOf
    rw [Equiv.symm_apply_apply]
  rw [h2, Fintype.prod_prod_type, Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The weights of the coordinates after tilting block `j` by `exp(s ‖x_j‖²)`. -/
noncomputable def cw (n : ℕ) (j : Lvl n) (s : ℝ) (k : Fin (dn n)) : ℝ :=
  3 / 4 - s * (if blockOf k = j then (1 : ℝ) else 0)

lemma cw_pos (j : Lvl n) {s : ℝ} (hs : s < 3 / 4) (k : Fin (dn n)) : 0 < cw n j s k := by
  unfold cw
  by_cases h : blockOf k = j
  · rw [if_pos h]
    linarith
  · rw [if_neg h]
    norm_num

lemma exponent_eq (x : Point (dn n)) (j : Lvl n) (s : ℝ) :
    -(3 / 4 * ‖x‖ ^ 2) + s * ‖blk x j‖ ^ 2 = -∑ k, cw n j s k * x k ^ 2 := by
  have h : ∀ k : Fin (dn n), cw n j s k * x k ^ 2 =
      3 / 4 * x k ^ 2 - s * ((if blockOf k = j then (1 : ℝ) else 0) * x k ^ 2) := fun k => by
    unfold cw
    ring
  simp only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← norm_blk_sq,
    ← EuclideanSpace.real_norm_sq_eq]
  ring

/-- **Exponential Markov for one block.** -/
theorem gammaN_block_le (n : ℕ) (j : Lvl n) {s : ℝ} (hs : s < 3 / 4) (r : ℝ) :
    gammaN n {x | r ≤ s * ‖blk x j‖ ^ 2} ≤
      ENNReal.ofReal (Real.exp (-r) * Real.sqrt (3 / 4 / (3 / 4 - s)) ^ n) := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ∏ _k : Fin (dn n), Real.sqrt (Real.pi / (3 / 4)) := ⟨_, rfl⟩
  have hz0 : 0 < z := by
    rw [hz]
    exact prod_sqrt_pos _
  have hq : Continuous fun x : Point (dn n) => s * ‖blk x j‖ ^ 2 := by
    simp only [norm_blk_sq]
    exact continuous_const.mul (continuous_finset_sum _ fun k _ =>
      continuous_const.mul ((continuous_coord k).pow 2))
  have hA : MeasurableSet {x : Point (dn n) | r ≤ s * ‖blk x j‖ ^ 2} :=
    (isClosed_le continuous_const hq).measurableSet
  have hpt : ∀ x : Point (dn n),
      ({x : Point (dn n) | r ≤ s * ‖blk x j‖ ^ 2}).indicator (gibbsDensity Bq) x ≤
        ENNReal.ofReal (Real.exp (-r)) *
          ENNReal.ofReal (Real.exp (-∑ k, cw n j s k * x k ^ 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← exponent_eq]
    by_cases hx : x ∈ {x : Point (dn n) | r ≤ s * ‖blk x j‖ ^ 2}
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hx' : r ≤ s * ‖blk x j‖ ^ 2 := hx
      show -(3 / 4 * ‖x‖ ^ 2) ≤ -r + (-(3 / 4 * ‖x‖ ^ 2) + s * ‖blk x j‖ ^ 2)
      linarith
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hint : ∫⁻ x in {x : Point (dn n) | r ≤ s * ‖blk x j‖ ^ 2}, gibbsDensity Bq x ≤
      ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal (∏ k, Real.sqrt (Real.pi / cw n j s k)) := by
    rw [← lintegral_indicator hA, ← lintegral_exp_neg_weighted (cw n j s) (cw_pos j hs),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hpt
  have hratio : (∏ k, Real.sqrt (Real.pi / cw n j s k)) / z =
      Real.sqrt (3 / 4 / (3 / 4 - s)) ^ n := by
    rw [hz, ← Finset.prod_div_distrib, ← prod_block j (Real.sqrt (3 / 4 / (3 / 4 - s)))]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hc := cw_pos j hs k
    rw [← Real.sqrt_div (by positivity)]
    have e : Real.pi / cw n j s k / (Real.pi / (3 / 4)) = 3 / 4 / cw n j s k := by
      field_simp
    rw [e]
    by_cases h : blockOf k = j
    · have hcw : cw n j s k = 3 / 4 - s := by
        unfold cw
        rw [if_pos h, mul_one]
      rw [if_pos h, hcw]
    · have hcw : cw n j s k = 3 / 4 := by
        unfold cw
        rw [if_neg h, mul_zero, sub_zero]
      rw [if_neg h, hcw, div_self (by norm_num), Real.sqrt_one]
  unfold gammaN gibbs
  rw [Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul, partition_Bq, ← hz]
  calc (ENNReal.ofReal z)⁻¹ * ∫⁻ x in {x : Point (dn n) | r ≤ s * ‖blk x j‖ ^ 2},
        gibbsDensity Bq x
      ≤ (ENNReal.ofReal z)⁻¹ * (ENNReal.ofReal (Real.exp (-r)) *
          ENNReal.ofReal (∏ k, Real.sqrt (Real.pi / cw n j s k))) := mul_le_mul_right hint _
    _ = ENNReal.ofReal (Real.exp (-r) * Real.sqrt (3 / 4 / (3 / 4 - s)) ^ n) := by
        rw [← hratio, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (ENNReal.ofReal z)⁻¹,
          ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hz0, mul_div_assoc]

lemma gammaN_upper_tail (n : ℕ) (j : Lvl n) :
    gammaN n {x | 0.9 * Real.sqrt n < ‖blk x j‖} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) / 1000)) := by
  have hsub : {x : Point (dn n) | 0.9 * Real.sqrt n < ‖blk x j‖} ⊆
      {x | (1 / 8 : ℝ) * (81 / 100 * n) ≤ (1 / 8 : ℝ) * ‖blk x j‖ ^ 2} := by
    intro x hx
    have hx' : 0.9 * Real.sqrt n < ‖blk x j‖ := hx
    have h0 : (0 : ℝ) ≤ 0.9 * Real.sqrt n := by positivity
    have h1 : (0.9 * Real.sqrt n) ^ 2 ≤ ‖blk x j‖ ^ 2 := pow_le_pow_left₀ h0 hx'.le 2
    have h2 : (0.9 * Real.sqrt n) ^ 2 = 81 / 100 * n := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      norm_num
    show (1 / 8 : ℝ) * (81 / 100 * n) ≤ (1 / 8 : ℝ) * ‖blk x j‖ ^ 2
    linarith
  refine (measure_mono hsub).trans
    ((gammaN_block_le n j (by norm_num : (1 / 8 : ℝ) < 3 / 4) _).trans
      (ENNReal.ofReal_le_ofReal ?_))
  have hρ : Real.sqrt (3 / 4 / (3 / 4 - 1 / 8)) ≤ Real.exp (401 / 4000) := by
    have h1 : Real.sqrt (3 / 4 / (3 / 4 - 1 / 8)) ≤ 4401 / 4000 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have h2 := Real.add_one_le_exp (401 / 4000 : ℝ)
    linarith
  have hpow : Real.sqrt (3 / 4 / (3 / 4 - 1 / 8)) ^ n ≤ Real.exp (n * (401 / 4000)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ n
  calc Real.exp (-(1 / 8 * (81 / 100 * (n : ℝ)))) * Real.sqrt (3 / 4 / (3 / 4 - 1 / 8)) ^ n
      ≤ Real.exp (-(1 / 8 * (81 / 100 * (n : ℝ)))) * Real.exp (n * (401 / 4000)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) / 1000) := by
        rw [← Real.exp_add]
        congr 1
        ring

lemma gammaN_lower_tail (n : ℕ) (j : Lvl n) :
    gammaN n {x | ‖blk x j‖ < 0.75 * Real.sqrt n} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) / 1000)) := by
  have hsub : {x : Point (dn n) | ‖blk x j‖ < 0.75 * Real.sqrt n} ⊆
      {x | (-(1 / 8) : ℝ) * (9 / 16 * n) ≤ (-(1 / 8) : ℝ) * ‖blk x j‖ ^ 2} := by
    intro x hx
    have hx' : ‖blk x j‖ < 0.75 * Real.sqrt n := hx
    have h1 : ‖blk x j‖ ^ 2 ≤ (0.75 * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx'.le 2
    have h2 : (0.75 * Real.sqrt n) ^ 2 = 9 / 16 * n := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      norm_num
    show (-(1 / 8) : ℝ) * (9 / 16 * n) ≤ (-(1 / 8) : ℝ) * ‖blk x j‖ ^ 2
    linarith
  refine (measure_mono hsub).trans
    ((gammaN_block_le n j (by norm_num : (-(1 / 8) : ℝ) < 3 / 4) _).trans
      (ENNReal.ofReal_le_ofReal ?_))
  have hρ : Real.sqrt (3 / 4 / (3 / 4 - -(1 / 8))) ≤ Real.exp (-(1141 / 16000)) := by
    have h1 : Real.sqrt (3 / 4 / (3 / 4 - -(1 / 8))) ≤ 14859 / 16000 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    have h2 := Real.add_one_le_exp (-(1141 / 16000) : ℝ)
    linarith
  have hpow : Real.sqrt (3 / 4 / (3 / 4 - -(1 / 8))) ^ n ≤
      Real.exp (n * (-(1141 / 16000))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ n
  calc Real.exp (-(-(1 / 8) * (9 / 16 * (n : ℝ)))) * Real.sqrt (3 / 4 / (3 / 4 - -(1 / 8))) ^ n
      ≤ Real.exp (-(-(1 / 8) * (9 / 16 * (n : ℝ)))) * Real.exp (n * (-(1141 / 16000))) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) / 1000) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **(53)**, with the rate `e^{-n/1000}`. -/
theorem gammaN_shell_compl_le (n : ℕ) :
    gammaN n (shell n)ᶜ ≤
      ENNReal.ofReal (2 * ((hh n : ℝ) + 1) * Real.exp (-(n : ℝ) / 1000)) := by
  have hsub : (shell n)ᶜ ⊆ Set.iUnion fun j : Lvl n =>
      {x : Point (dn n) | 0.9 * Real.sqrt n < ‖blk x j‖} ∪
        {x | ‖blk x j‖ < 0.75 * Real.sqrt n} := by
    intro x hx
    by_contra hcon
    refine hx fun j => ?_
    have h1 : ¬ (0.9 * Real.sqrt n < ‖blk x j‖) := fun h =>
      hcon (Set.mem_iUnion.2 ⟨j, Or.inl h⟩)
    have h2 : ¬ (‖blk x j‖ < 0.75 * Real.sqrt n) := fun h =>
      hcon (Set.mem_iUnion.2 ⟨j, Or.inr h⟩)
    exact ⟨not_lt.1 h2, not_lt.1 h1⟩
  have hj : ∀ j : Lvl n, gammaN n ({x : Point (dn n) | 0.9 * Real.sqrt n < ‖blk x j‖} ∪
      {x | ‖blk x j‖ < 0.75 * Real.sqrt n}) ≤
        ENNReal.ofReal (2 * Real.exp (-(n : ℝ) / 1000)) := fun j => by
    refine (measure_union_le _ _).trans ?_
    rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    exact add_le_add (gammaN_upper_tail n j) (gammaN_lower_tail n j)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast (hh n + 1), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  push_cast
  ring

end SampQueryLB.Dev.Mass

end

-- ==================== P2M.SampQueryLB.Gauss.Split ====================

section

/-!
# Splitting off one coordinate of a standard Gaussian

For a unit vector `e` of a finite-dimensional Euclidean space `E` and `G ∼ N(0, I_E)`, the
coordinate `⟨e, G⟩` is `N(0, 1)` and independent of the rest `G − ⟨e, G⟩ e`. This is the one-step
form of the Gaussian conditioning lemma (Zhou, Suzuki, arXiv:2611.05813, Lemma 3.4, p. 17).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma cov_inner_stdGaussian (x y : E) :
    cov[fun u : E => ⟪x, u⟫, fun u : E => ⟪y, u⟫; stdGaussian E] = ⟪x, y⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply]

/-- The coordinate along a unit vector and the orthogonal remainder, as one linear map. -/
noncomputable def splitMap (e : E) : E →L[ℝ] ℝ × E :=
  (innerSL ℝ e).prod (ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma splitMap_apply (e G : E) : splitMap e G = (⟪e, G⟫, G - ⟪e, G⟫ • e) := by
  simp [splitMap, innerSL_apply_apply]

theorem stdGaussian_split (e : E) (he : ‖e‖ = 1) :
    (stdGaussian E).map (fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) =
      (gaussianReal 0 1).prod ((stdGaussian E).map (fun G : E => G - ⟪e, G⟫ • e)) := by
  have hpair : HasGaussianLaw (fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) (stdGaussian E) := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (splitMap e)
    simpa using h
  have hind : IndepFun (fun G : E => ⟪e, G⟫) (fun G : E => G - ⟪e, G⟫ • e) (stdGaussian E) := by
    refine hpair.indepFun_of_covariance_inner fun x y => ?_
    have h1 : (fun G : E => ⟪x, ⟪e, G⟫⟫) = fun G : E => ⟪x • e, G⟫ := by
      funext G
      rw [real_inner_smul_left]
      simp [mul_comm]
    have h2 : (fun G : E => ⟪y, G - ⟪e, G⟫ • e⟫) = fun G : E => ⟪y - ⟪y, e⟫ • e, G⟫ := by
      funext G
      rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
      ring
    rw [h1, h2, cov_inner_stdGaussian, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      real_inner_comm e y]
    ring
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind
  have hX1 : (stdGaussian E).map (fun G : E => ⟪e, G⟫) = gaussianReal 0 1 := by
    have hfun : (fun G : E => ⟪e, G⟫) = ⇑(innerSL ℝ e) := by
      funext G; rw [innerSL_apply_apply]
    have hgl : HasGaussianLaw (⇑(innerSL ℝ e)) (stdGaussian E) := by
      rw [← hfun]; exact hpair.fst
    rw [hfun, hgl.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, he]
    simp
  rw [hmap, hX1]

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.OneDim ====================

section

/-!
# One-dimensional Gaussian comparisons

Two facts about `gaussianReal μ v` with `v ≠ 0`, used step by step in the proof of the Gaussian
decoupling theorem (Zhou, Suzuki, arXiv:2611.05813, Theorem 3, Facts 2 and 3, pp. 20–22):

* the density of `N(μ, v)` is the density of `N(μ', v')` times
  `√(v'/v) exp(−(x−μ)²/(2v) + (x−μ')²/(2v'))`, so an integral against `N(μ, v)` is bounded by an
  integral against `N(μ', v')` as soon as the integrands compare after multiplying by this ratio
  (no measurability of the integrands is needed);
* `∫ (x − μ)² / v dN(μ, v) = 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

/-- An integral against a nondegenerate Gaussian is a Lebesgue integral with the Gaussian
density, for an arbitrary integrand. -/
lemma lintegral_gaussianReal_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂(gaussianReal μ v) = ∫⁻ x, gaussianPDF μ v x * g x := by
  rw [gaussianReal_of_var_ne_zero μ hv,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_gaussianPDF μ v)
      (ae_of_all _ fun x => gaussianPDF_lt_top)]
  rfl

/-- The ratio of two Gaussian densities. -/
lemma gaussianPDFReal_eq_mul (μ μ' : ℝ) {v v' : ℝ≥0} (hv : v ≠ 0) (hv' : v' ≠ 0) (x : ℝ) :
    gaussianPDFReal μ v x = gaussianPDFReal μ' v' x *
      (Real.sqrt (v' / v) *
        Real.exp (-(x - μ) ^ 2 / (2 * v) + (x - μ') ^ 2 / (2 * v'))) := by
  have ha : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have ha' : (0 : ℝ) < v' := by exact_mod_cast pos_iff_ne_zero.2 hv'
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 ha
  have hs' : 0 < Real.sqrt v' := Real.sqrt_pos.2 ha'
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
    Real.sqrt_mul (by positivity) _
  have e2 : Real.sqrt (2 * Real.pi * v') = Real.sqrt (2 * Real.pi) * Real.sqrt v' :=
    Real.sqrt_mul (by positivity) _
  have e3 : Real.sqrt ((v' : ℝ) / v) = Real.sqrt v' / Real.sqrt v := Real.sqrt_div ha'.le _
  have e4 : Real.exp (-(x - μ) ^ 2 / (2 * v)) =
      Real.exp (-(x - μ') ^ 2 / (2 * v')) *
        Real.exp (-(x - μ) ^ 2 / (2 * v) + (x - μ') ^ 2 / (2 * v')) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only
  rw [e1, e2, e3, e4]
  field_simp

/-- Comparison of integrals against two nondegenerate Gaussians through the density ratio. -/
lemma lintegral_gaussianReal_le_of_ratio (μ μ' : ℝ) {v v' : ℝ≥0} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (h g : ℝ → ℝ≥0∞)
    (hle : ∀ x, ENNReal.ofReal (Real.sqrt (v' / v) *
      Real.exp (-(x - μ) ^ 2 / (2 * v) + (x - μ') ^ 2 / (2 * v'))) * h x ≤ g x) :
    ∫⁻ x, h x ∂(gaussianReal μ v) ≤ ∫⁻ x, g x ∂(gaussianReal μ' v') := by
  rw [lintegral_gaussianReal_eq μ hv, lintegral_gaussianReal_eq μ' hv']
  refine lintegral_mono fun x => ?_
  show ENNReal.ofReal (gaussianPDFReal μ v x) * h x ≤
    ENNReal.ofReal (gaussianPDFReal μ' v' x) * g x
  rw [gaussianPDFReal_eq_mul μ μ' hv hv' x,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_assoc]
  exact mul_le_mul_right (hle x) _

/-- `∫ (x − μ)² / v dN(μ, v) = 1`. -/
lemma lintegral_sq_div_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, ENNReal.ofReal ((x - μ) ^ 2 / v) ∂(gaussianReal μ v) = 1 := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal μ v) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have h1 : ∫⁻ x, ENNReal.ofReal ((x - μ) ^ 2) ∂(gaussianReal μ v) = ENNReal.ofReal v := by
    have h2 := evariance_eq_lintegral_ofReal (fun x : ℝ => x) (gaussianReal μ v)
    simp only [integral_id_gaussianReal] at h2
    rw [← h2, ← ofReal_variance hmem, variance_fun_id_gaussianReal]
  have h3 : ∀ x : ℝ, ENNReal.ofReal ((x - μ) ^ 2 / v) =
      ENNReal.ofReal ((x - μ) ^ 2) * ENNReal.ofReal ((v : ℝ)⁻¹) := by
    intro x
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [h3]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, h1, ← ENNReal.ofReal_mul hv0.le,
    mul_inv_cancel₀ hv0.ne', ENNReal.ofReal_one]

/-- `∫ (B + c (x − μ)² / v) dN(μ, v) = B + c` for `B, c ≥ 0`. -/
lemma lintegral_add_mul_sq_div_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {B c : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (B + c * ((x - μ) ^ 2 / v)) ∂(gaussianReal μ v) =
      ENNReal.ofReal (B + c) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have h : ∀ x : ℝ, ENNReal.ofReal (B + c * ((x - μ) ^ 2 / v)) =
      ENNReal.ofReal B + ENNReal.ofReal c * ENNReal.ofReal ((x - μ) ^ 2 / v) := by
    intro x
    rw [ENNReal.ofReal_add hB (mul_nonneg hc (div_nonneg (sq_nonneg _) hv0.le)),
      ENNReal.ofReal_mul hc]
  simp_rw [h]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sq_div_gaussianReal μ hv, mul_one,
    ENNReal.ofReal_add hB hc]

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Mass.Shift ====================

section

/-!
# Translations and isometries of a standard Gaussian

For `G ∼ N(0, I_E)` on a finite-dimensional Euclidean space `E` and `b ∈ E`,
`E[e^{-⟨G, b⟩} g(G)] = e^{‖b‖²/2} E[g(G − b)]` (completing the square), and the law of `G` is
invariant under linear isometries. These are the two facts about the coefficient law used in the
first-moment computations of Zhou, Suzuki, arXiv:2611.05813, §6.2 (pp. 50–52).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SampQueryLB.Dev.Mass

/-- Completing the square in one variable. -/
lemma lintegral_exp_mul_gaussianReal (s : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(s * t))) * g t ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (s ^ 2 / 2)) * ∫⁻ t, g (t - s) ∂(gaussianReal 0 1) := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hL := Gauss.lintegral_gaussianReal_eq 0 h1
    (fun t => ENNReal.ofReal (Real.exp (-(s * t))) * g t)
  have hR := Gauss.lintegral_gaussianReal_eq 0 h1 (fun t => g (t - s))
  have hT := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun t => gaussianPDF 0 1 t * g (t - s)) s
  rw [hL, hR, ← hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  have hreal : gaussianPDFReal 0 1 t * Real.exp (-(s * t)) =
      Real.exp (s ^ 2 / 2) * gaussianPDFReal 0 1 (t + s) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    rw [mul_assoc, mul_left_comm (Real.exp (s ^ 2 / 2)), ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  show ENNReal.ofReal (gaussianPDFReal 0 1 t) * (ENNReal.ofReal (Real.exp (-(s * t))) * g t) =
    ENNReal.ofReal (Real.exp (s ^ 2 / 2)) *
      (ENNReal.ofReal (gaussianPDFReal 0 1 (t + s)) * g (t + s - s))
  rw [add_sub_cancel_right, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    hreal]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Completing the square.** `E[e^{-⟨G, b⟩} g(G)] = e^{‖b‖²/2} E[g(G − b)]`. -/
theorem lintegral_exp_inner_mul (b : E) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ G, ENNReal.ofReal (Real.exp (-⟪G, b⟫)) * g G ∂stdGaussian E =
      ENNReal.ofReal (Real.exp (‖b‖ ^ 2 / 2)) * ∫⁻ G, g (G - b) ∂stdGaussian E := by
  by_cases hb : b = 0
  · subst hb
    simp
  have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb
  obtain ⟨e, he⟩ : ∃ e : E, e = ‖b‖⁻¹ • b := ⟨_, rfl⟩
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hbn.ne']
  have hbe : b = ‖b‖ • e := by
    rw [he, smul_smul, mul_inv_cancel₀ hbn.ne', one_smul]
  have hsplit := Gauss.stdGaussian_split e hen
  have hm2 : Measurable fun G : E => G - ⟪e, G⟫ • e := by fun_prop
  have hm : Measurable fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e) := by fun_prop
  have : IsProbabilityMeasure ((stdGaussian E).map (fun G : E => G - ⟪e, G⟫ • e)) :=
    Measure.isProbabilityMeasure_map hm2.aemeasurable
  have key : ∀ F : ℝ × E → ℝ≥0∞, Measurable F →
      ∫⁻ G, F (⟪e, G⟫, G - ⟪e, G⟫ • e) ∂stdGaussian E =
        ∫⁻ r, ∫⁻ t, F (t, r) ∂(gaussianReal 0 1)
          ∂((stdGaussian E).map (fun G : E => G - ⟪e, G⟫ • e)) := by
    intro F hF
    rw [← lintegral_map hF hm, hsplit, lintegral_prod_symm _ hF.aemeasurable]
  have hF1 : Measurable fun q : ℝ × E =>
      ENNReal.ofReal (Real.exp (-(‖b‖ * q.1))) * g (q.1 • e + q.2) :=
    ((measurable_const.mul measurable_fst).neg.exp.ennreal_ofReal).mul
      (hg.comp ((measurable_fst.smul_const e).add measurable_snd))
  have hF2 : Measurable fun q : ℝ × E => g (q.1 • e + q.2 - b) :=
    hg.comp (((measurable_fst.smul_const e).add measurable_snd).sub_const b)
  have hrec : ∀ G : E, ⟪e, G⟫ • e + (G - ⟪e, G⟫ • e) = G := fun G => by abel
  have hinner : ∀ G : E, ⟪G, b⟫ = ‖b‖ * ⟪e, G⟫ := fun G => by
    rw [hbe, real_inner_smul_right, real_inner_comm, norm_smul, norm_norm, hen, mul_one]
  have hL : ∫⁻ G, ENNReal.ofReal (Real.exp (-⟪G, b⟫)) * g G ∂stdGaussian E =
      ∫⁻ G, (fun q : ℝ × E => ENNReal.ofReal (Real.exp (-(‖b‖ * q.1))) * g (q.1 • e + q.2))
        (⟪e, G⟫, G - ⟪e, G⟫ • e) ∂stdGaussian E :=
    lintegral_congr fun G => by
      show _ = ENNReal.ofReal (Real.exp (-(‖b‖ * ⟪e, G⟫))) * g (⟪e, G⟫ • e + (G - ⟪e, G⟫ • e))
      rw [hrec, hinner]
  have hR : ∫⁻ G, g (G - b) ∂stdGaussian E =
      ∫⁻ G, (fun q : ℝ × E => g (q.1 • e + q.2 - b)) (⟪e, G⟫, G - ⟪e, G⟫ • e) ∂stdGaussian E :=
    lintegral_congr fun G => by
      show _ = g (⟪e, G⟫ • e + (G - ⟪e, G⟫ • e) - b)
      rw [hrec]
  rw [hL, hR, key _ hF1, key _ hF2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun r => ?_
  have h1 := lintegral_exp_mul_gaussianReal ‖b‖ (fun t => g (t • e + r))
  have h2 : ∀ t : ℝ, (t - ‖b‖) • e + r = t • e + r - b := fun t => by
    rw [sub_smul, ← hbe]
    abel
  simp only [h2] at h1
  exact h1

/-- The Gaussian moment generating function. -/
theorem lintegral_exp_neg_inner (b : E) :
    ∫⁻ G, ENNReal.ofReal (Real.exp (-⟪G, b⟫)) ∂stdGaussian E =
      ENNReal.ofReal (Real.exp (‖b‖ ^ 2 / 2)) := by
  have h := lintegral_exp_inner_mul b (g := fun _ : E => (1 : ℝ≥0∞)) measurable_const
  simpa using h

/-- Completing the square for the indicator of a set. -/
theorem lintegral_exp_inner_indicator (b : E) {D : Set E} (hD : MeasurableSet D) :
    ∫⁻ G, D.indicator (fun G => ENNReal.ofReal (Real.exp (-⟪G, b⟫))) G ∂stdGaussian E =
      ENNReal.ofReal (Real.exp (‖b‖ ^ 2 / 2)) * stdGaussian E {G | G - b ∈ D} := by
  have h := lintegral_exp_inner_mul b (g := D.indicator fun _ : E => (1 : ℝ≥0∞))
    (measurable_const.indicator hD)
  have hL : ∀ G : E, D.indicator (fun G => ENNReal.ofReal (Real.exp (-⟪G, b⟫))) G =
      ENNReal.ofReal (Real.exp (-⟪G, b⟫)) * D.indicator (fun _ : E => (1 : ℝ≥0∞)) G := fun G => by
    by_cases hG : G ∈ D
    · rw [Set.indicator_of_mem hG, Set.indicator_of_mem hG, mul_one]
    · rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem hG, mul_zero]
  have hset : MeasurableSet {G : E | G - b ∈ D} := (measurable_id.sub_const b) hD
  have hR : ∫⁻ G, D.indicator (fun _ : E => (1 : ℝ≥0∞)) (G - b) ∂stdGaussian E =
      stdGaussian E {G | G - b ∈ D} := by
    rw [← lintegral_indicator_one hset]
    rfl
  simp only [hL]
  rw [h, hR]

/-- The standard Gaussian is invariant under linear isometries. -/
lemma lintegral_comp_isometry (f : E ≃ₗᵢ[ℝ] E) (F : E → ℝ≥0∞) :
    ∫⁻ G, F (f G) ∂stdGaussian E = ∫⁻ G, F G ∂stdGaussian E := by
  have h := stdGaussian_map (E := E) f
  have h2 := lintegral_map_equiv F f.toHomeomorph.toMeasurableEquiv (μ := stdGaussian E)
  calc ∫⁻ G, F (f G) ∂stdGaussian E = ∫⁻ G, F G ∂((stdGaussian E).map f) := h2.symm
    _ = ∫⁻ G, F G ∂stdGaussian E := by rw [h]

end SampQueryLB.Dev.Mass

end

-- ==================== P2M.SampQueryLB.Tensor.Telescope ====================

section

/-!
# A telescoping estimate for products of orthogonal projections

Used for the angle between two tensor subspaces (Zhou, Suzuki, arXiv:2611.05813, Appendix A,
Lemmas A.1 and A.2). Let `R_1, …, R_m` be orthogonal projections of a real inner product space, not
necessarily commuting, and `Π = (1 − R_1) ⋯ (1 − R_m)`. Then for all `X`, `Y`

`(⟨X, Y⟩ − ⟨X, Π Y⟩)² ≤ (Σ_g ‖R_g X‖²) (‖Y‖² − ‖Π Y‖²)`,

because `Y − Π Y = Σ_g R_g Π_{>g} Y` and `Σ_g ‖R_g Π_{>g} Y‖² = ‖Y‖² − ‖Π Y‖²` by Pythagoras for each
projection. In particular `⟨X, Y⟩² ≤ (Σ_g ‖R_g X‖²) ‖Y‖²` when `Π Y = 0` (`telescope_zero`), which
replaces the simultaneous diagonalization of commuting projections in Lemma A.2. Applied twice
(`two_level`) it also replaces the dual tensor of Lemma A.1.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthogonal projection, as an endomorphism: idempotent and symmetric. -/
structure IsProj (R : Module.End ℝ H) : Prop where
  idem : ∀ x, R (R x) = R x
  symm : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫

lemma IsProj.inner_self {R : Module.End ℝ H} (hR : IsProj R) (x y : H) :
    ⟪R x, R y⟫ = ⟪x, R y⟫ := by
  rw [hR.symm, hR.idem]

lemma IsProj.norm_sq {R : Module.End ℝ H} (hR : IsProj R) (y : H) :
    ‖y‖ ^ 2 = ‖R y‖ ^ 2 + ‖y - R y‖ ^ 2 := by
  have h0 : ⟪R y, y - R y⟫ = 0 := by
    rw [inner_sub_right, hR.inner_self y y, hR.symm y y, sub_self]
  have h1 : y = R y + (y - R y) := by abel
  calc ‖y‖ ^ 2 = ‖R y + (y - R y)‖ ^ 2 := by rw [← h1]
    _ = ‖R y‖ ^ 2 + ‖y - R y‖ ^ 2 := by rw [norm_add_sq_real, h0]; ring

lemma IsProj.norm_le {R : Module.End ℝ H} (hR : IsProj R) (y : H) : ‖R y‖ ≤ ‖y‖ := by
  have h := hR.norm_sq y
  have h1 : ‖R y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y - R y‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

lemma IsProj.norm_sub_le {R : Module.End ℝ H} (hR : IsProj R) (y : H) : ‖y - R y‖ ≤ ‖y‖ := by
  have h := hR.norm_sq y
  have h1 : ‖y - R y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖R y‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

/-- `(1 − R_1) ⋯ (1 − R_m)`. -/
def killOp (Rs : List (Module.End ℝ H)) : Module.End ℝ H := (Rs.map fun R => 1 - R).prod

lemma killOp_nil : killOp ([] : List (Module.End ℝ H)) = 1 := rfl

lemma killOp_cons (R : Module.End ℝ H) (Rs : List (Module.End ℝ H)) (y : H) :
    killOp (R :: Rs) y = killOp Rs y - R (killOp Rs y) := by
  simp [killOp, List.map_cons, List.prod_cons]

lemma add_sq_le_of_sq_le {d e p q u v : ℝ} (hd : d ^ 2 ≤ q * v) (he : e ^ 2 ≤ p * u)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (d + e) ^ 2 ≤ (p + q) * (u + v) := by
  have h1 : (d * e) ^ 2 ≤ ((p * v + q * u) / 2) ^ 2 := by
    have h2 : d ^ 2 * e ^ 2 ≤ q * v * (p * u) :=
      mul_le_mul hd he (sq_nonneg e) (mul_nonneg hq hv)
    nlinarith [sq_nonneg (p * v - q * u)]
  have h3 : |d * e| ≤ (p * v + q * u) / 2 :=
    abs_le_of_sq_le_sq h1 (by positivity)
  have h4 := (abs_le.1 h3).2
  nlinarith

/-- **The telescoping estimate.** -/
theorem telescope (Rs : List (Module.End ℝ H)) (hRs : ∀ R ∈ Rs, IsProj R) (X Y : H) :
    (⟪X, Y⟫ - ⟪X, killOp Rs Y⟫) ^ 2 ≤
        (Rs.map fun R => ‖R X‖ ^ 2).sum * (‖Y‖ ^ 2 - ‖killOp Rs Y‖ ^ 2) ∧
      ‖killOp Rs Y‖ ≤ ‖Y‖ := by
  induction Rs with
  | nil => simp [killOp_nil]
  | cons R Rs ih =>
    have hR : IsProj R := hRs R List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun R' hR' => hRs R' (List.mem_cons_of_mem _ hR')
    obtain ⟨Y', hY'⟩ : ∃ Y' : H, Y' = killOp Rs Y := ⟨_, rfl⟩
    rw [← hY'] at ih1 ih2
    rw [killOp_cons, ← hY']
    have hpy := hR.norm_sq Y'
    have hS : 0 ≤ (Rs.map fun R => ‖R X‖ ^ 2).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨R', _, rfl⟩ := List.mem_map.1 hx
        positivity
    have hv : 0 ≤ ‖Y‖ ^ 2 - ‖Y'‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg Y') ih2 2
      linarith
    have he : ⟪X, R Y'⟫ ^ 2 ≤ ‖R X‖ ^ 2 * ‖R Y'‖ ^ 2 := by
      rw [← hR.inner_self X Y', ← mul_pow]
      have h1 := abs_le.1 (abs_real_inner_le_norm (R X) (R Y'))
      exact sq_le_sq' h1.1 h1.2
    constructor
    · have e1 : ⟪X, Y⟫ - ⟪X, Y' - R Y'⟫ = (⟪X, Y⟫ - ⟪X, Y'⟫) + ⟪X, R Y'⟫ := by
        rw [inner_sub_right]; ring
      have e2 : ‖Y‖ ^ 2 - ‖Y' - R Y'‖ ^ 2 = ‖R Y'‖ ^ 2 + (‖Y‖ ^ 2 - ‖Y'‖ ^ 2) := by
        rw [hpy]; ring
      rw [e1, e2, List.map_cons, List.sum_cons]
      exact add_sq_le_of_sq_le ih1 he (sq_nonneg _) hS (sq_nonneg _) hv
    · exact (hR.norm_sub_le Y').trans ih2

/-- If the product of the complements annihilates `Y`, then
`⟨X, Y⟩² ≤ (Σ_g ‖R_g X‖²) ‖Y‖²`. -/
theorem telescope_zero (Rs : List (Module.End ℝ H)) (hRs : ∀ R ∈ Rs, IsProj R) (X Y : H)
    (hY : killOp Rs Y = 0) :
    ⟪X, Y⟫ ^ 2 ≤ (Rs.map fun R => ‖R X‖ ^ 2).sum * ‖Y‖ ^ 2 := by
  have h := (telescope Rs hRs X Y).1
  rw [hY, inner_zero_right, norm_zero] at h
  simpa using h

/-- **Two levels.** Each projection `R g` of a list comes with a second list `Ss g`. If `Y` is
annihilated by the complements of the `R g`, `X` by the complements of every `Ss g`, and
`‖S (R g) W‖ ≤ a ‖R g W‖` for `S` in `Ss g`, then `⟨X, Y⟩² ≤ N₂ N₁ a² ‖X‖² ‖Y‖²`, with `N₂`, `N₁`
bounds for the lengths of the lists. -/
theorem two_level {γ : Type*} (gs : List γ) (R : γ → Module.End ℝ H)
    (Ss : γ → List (Module.End ℝ H)) (hRs : ∀ g ∈ gs, IsProj (R g))
    (hSs : ∀ g ∈ gs, ∀ S ∈ Ss g, IsProj S) {a : ℝ}
    (hdecay : ∀ g ∈ gs, ∀ S ∈ Ss g, ∀ W : H, ‖S (R g W)‖ ≤ a * ‖R g W‖) {N₁ N₂ : ℕ}
    (hN₁ : ∀ g ∈ gs, (Ss g).length ≤ N₁) (hN₂ : gs.length ≤ N₂) (X Y : H)
    (hY : killOp (gs.map R) Y = 0) (hX : ∀ g ∈ gs, killOp (Ss g) X = 0) :
    ⟪X, Y⟫ ^ 2 ≤ (N₂ : ℝ) * N₁ * a ^ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  have hone : ∀ g ∈ gs, ‖R g X‖ ^ 2 ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 := by
    intro g hg
    have hRp := hRs g hg
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖R g X‖ ^ 2 := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have h1 := telescope_zero (Ss g) (hSs g hg) (R g X) X (hX g hg)
    have h2 : ⟪R g X, X⟫ = t := by
      rw [ht, hRp.symm X X, ← hRp.inner_self X X, real_inner_self_eq_norm_sq]
    have h3 : ((Ss g).map fun S => ‖S (R g X)‖ ^ 2).sum ≤ (N₁ : ℝ) * (a ^ 2 * t) := by
      have h4 : ∀ x ∈ (Ss g).map (fun S => ‖S (R g X)‖ ^ 2), x ≤ a ^ 2 * t := by
        intro x hx
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hx
        have h5 := hdecay g hg S hS X
        have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        rw [mul_pow, ← ht] at h6
        exact h6
      have h7 := List.sum_le_card_nsmul _ _ h4
      rw [List.length_map, nsmul_eq_mul] at h7
      have h8 : ((Ss g).length : ℝ) * (a ^ 2 * t) ≤ (N₁ : ℝ) * (a ^ 2 * t) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN₁ g hg) (by positivity)
      exact h7.trans h8
    rw [h2] at h1
    have h9 : t ^ 2 ≤ (N₁ : ℝ) * (a ^ 2 * t) * ‖X‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
    rw [← ht]
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]; positivity
    · have h10 : t * t ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 * t := by nlinarith
      exact le_of_mul_le_mul_right h10 hpos
  have hproj : ∀ R' ∈ gs.map R, IsProj R' := by
    intro R' hR'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR'
    exact hRs g hg
  have h1 := telescope_zero (gs.map R) hproj X Y hY
  have h2 : ((gs.map R).map fun R' => ‖R' X‖ ^ 2).sum ≤
      (N₂ : ℝ) * ((N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2) := by
    have h4 : ∀ x ∈ (gs.map R).map (fun R' => ‖R' X‖ ^ 2), x ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 := by
      intro x hx
      obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR'
      exact hone g hg
    have h7 := List.sum_le_card_nsmul _ _ h4
    rw [List.length_map, List.length_map, nsmul_eq_mul] at h7
    exact h7.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN₂) (by positivity))
  calc ⟪X, Y⟫ ^ 2 ≤ ((gs.map R).map fun R' => ‖R' X‖ ^ 2).sum * ‖Y‖ ^ 2 := h1
    _ ≤ (N₂ : ℝ) * ((N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2) * ‖Y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = _ := by ring

/-- If the projections of a list commute and the complements of two of them (at different
indices) already annihilate `Z`, then so does the product of all the complements. -/
lemma killOp_map_eq_zero {γ : Type*} [DecidableEq γ] (gs : List γ) (R : γ → Module.End ℝ H)
    (hcomm : ∀ g ∈ gs, ∀ g' ∈ gs, Commute (R g) (R g')) {g₁ g₂ : γ} (h₁ : g₁ ∈ gs)
    (h₂ : g₂ ∈ gs) (hne : g₁ ≠ g₂) (Z : H) (hZ : (1 - R g₁) ((1 - R g₂) Z) = 0) :
    killOp (gs.map R) Z = 0 := by
  have h₂' : g₂ ∈ gs.erase g₁ := (List.mem_erase_of_ne hne.symm).2 h₂
  have hperm : gs.Perm (((gs.erase g₁).erase g₂) ++ [g₁, g₂]) := by
    have p1 : gs.Perm (g₁ :: gs.erase g₁) := List.perm_cons_erase h₁
    have p2 : (gs.erase g₁).Perm (g₂ :: (gs.erase g₁).erase g₂) := List.perm_cons_erase h₂'
    have p3 : (g₁ :: gs.erase g₁).Perm (g₁ :: g₂ :: (gs.erase g₁).erase g₂) := p2.cons g₁
    have p4 : (g₁ :: g₂ :: (gs.erase g₁).erase g₂).Perm (((gs.erase g₁).erase g₂) ++ [g₁, g₂]) :=
      (List.perm_append_comm (l₁ := [g₁, g₂]) (l₂ := (gs.erase g₁).erase g₂))
    exact (p1.trans p3).trans p4
  have hpw : (gs.map fun g => 1 - R g).Pairwise Commute := by
    refine List.pairwise_of_forall_mem_list fun A hA B hB => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hA
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hB
    exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm g hg g' hg'))
  have hprod : killOp (gs.map R) =
      ((((gs.erase g₁).erase g₂) ++ [g₁, g₂]).map fun g => 1 - R g).prod := by
    unfold killOp
    rw [List.map_map]
    exact List.Perm.prod_eq' (hperm.map _) hpw
  rw [hprod, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Module.End.mul_apply, Module.End.mul_apply, hZ, map_zero]

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Slots ====================

section

/-!
# Projections acting on the slots of a tensor

A tensor of order `M` over `ℝ^n` is a function of a multi-index `ι : M → Fin n`. For a slot `m` and
vectors `a`, `b`, `slotOp m a b` is the rank-one operator `a bᵀ` acting on slot `m`:

`(slotOp m a b T)(ι) = a(ι m) Σ_c b(c) T(ι[m ↦ c])`.

Everything follows from one change of variables, the involution `(ι, c) ↦ (ι[m ↦ c], ι m)`
(`sum_swap`): the adjoint of `slotOp m a b` is `slotOp m b a`; operators at the same slot compose
like rank-one matrices; operators at different slots commute; and a pure tensor `⊗ v_m` is mapped
to `⟨b, v_m⟩` times the pure tensor with `v_m` replaced by `a`. For a unit vector `w`,
`slotOp m w w` is the orthogonal projection onto `w` in slot `m`, and `slotProd l w` is the
projection onto `⊗_{m ∈ l} w_m` in the slots of a list `l` without repetition. These are the
projections `R_{b,ν}` of the proof of Lemma A.2 of Zhou, Suzuki, arXiv:2611.05813 (p. 91).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}

/-- Tensors of order `M` over `ℝ^n`. -/
abbrev Ten (M : Type*) [Fintype M] [DecidableEq M] (n : ℕ) := EuclideanSpace ℝ (M → Fin n)

lemma inner_ten (T T' : Ten M n) : ⟪T, T'⟫ = ∑ ι, T ι * T' ι := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp [mul_comm]

/-- The change of variables `(ι, c) ↦ (ι[m ↦ c], ι m)`. -/
lemma sum_swap (m : M) (Ψ : (M → Fin n) → Fin n → ℝ) :
    ∑ ι, ∑ c, Ψ ι c = ∑ ι, ∑ c, Ψ (Function.update ι m c) (ι m) := by
  let e : (M → Fin n) × Fin n ≃ (M → Fin n) × Fin n :=
    { toFun := fun p => (Function.update p.1 m p.2, p.1 m)
      invFun := fun p => (Function.update p.1 m p.2, p.1 m)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp e (fun p => Ψ p.1 p.2)).symm

/-- The rank-one operator `a bᵀ` acting on slot `m`. -/
def slotOp (m : M) (a b : Fin n → ℝ) : Module.End ℝ (Ten M n) where
  toFun T := WithLp.toLp 2 fun ι => a (ι m) * ∑ c, b c * T (Function.update ι m c)
  map_add' T T' := by
    ext ι
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    ext ι
    simp [Finset.mul_sum, mul_left_comm]

lemma slotOp_apply (m : M) (a b : Fin n → ℝ) (T : Ten M n) (ι : M → Fin n) :
    slotOp m a b T ι = a (ι m) * ∑ c, b c * T (Function.update ι m c) := rfl

/-- The adjoint of `a bᵀ` is `b aᵀ`. -/
lemma slotOp_adjoint (m : M) (a b : Fin n → ℝ) (T T' : Ten M n) :
    ⟪slotOp m a b T, T'⟫ = ⟪T, slotOp m b a T'⟫ := by
  rw [inner_ten, inner_ten]
  have h1 : ∀ ι : M → Fin n, slotOp m a b T ι * T' ι =
      ∑ c, a (ι m) * b c * T (Function.update ι m c) * T' ι := by
    intro ι
    rw [slotOp_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∀ ι : M → Fin n, T ι * slotOp m b a T' ι =
      ∑ c, a c * b (ι m) * T ι * T' (Function.update ι m c) := by
    intro ι
    rw [slotOp_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp_rw [h1, h2]
  rw [sum_swap m]
  simp

/-- Two operators at the same slot compose like rank-one matrices. -/
lemma slotOp_comp_same (m : M) (a b a' b' : Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotOp m a' b' T) = (∑ c, b c * a' c) • slotOp m a b' T := by
  ext ι
  rw [PiLp.smul_apply, smul_eq_mul, slotOp_apply, slotOp_apply]
  have h : ∀ c : Fin n, b c * slotOp m a' b' T (Function.update ι m c) =
      b c * a' c * ∑ c', b' c' * T (Function.update ι m c') := by
    intro c
    rw [slotOp_apply]
    simp only [Function.update_self, Function.update_idem]
    ring
  simp_rw [h]
  rw [← Finset.sum_mul]
  ring

/-- Operators at different slots commute. -/
lemma slotOp_comm {m m' : M} (hne : m ≠ m') (a b a' b' : Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotOp m' a' b' T) = slotOp m' a' b' (slotOp m a b T) := by
  ext ι
  rw [slotOp_apply, slotOp_apply]
  have h1 : ∀ c : Fin n, b c * slotOp m' a' b' T (Function.update ι m c) =
      ∑ c', a' (ι m') * (b c * b' c') *
        T (Function.update (Function.update ι m c) m' c') := by
    intro c
    rw [slotOp_apply, Function.update_of_ne hne.symm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  have h2 : ∀ c' : Fin n, b' c' * slotOp m a b T (Function.update ι m' c') =
      ∑ c, a (ι m) * (b c * b' c') *
        T (Function.update (Function.update ι m c) m' c') := by
    intro c'
    rw [slotOp_apply, Function.update_of_ne hne, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Function.update_comm hne.symm]
    ring
  simp_rw [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by ring

lemma slotOp_commute {m m' : M} (hne : m ≠ m') (a b a' b' : Fin n → ℝ) :
    Commute (slotOp (n := n) m a b) (slotOp m' a' b') :=
  LinearMap.ext fun T => slotOp_comm hne a b a' b' T

/-- `w` is a unit vector. -/
def IsUnitVec (w : Fin n → ℝ) : Prop := ∑ c, w c * w c = 1

/-- For a unit vector `w`, `w wᵀ` at slot `m` is an orthogonal projection. -/
lemma slotOp_isProj (m : M) {w : Fin n → ℝ} (hw : IsUnitVec w) :
    IsProj (slotOp (M := M) m w w) where
  idem T := by rw [slotOp_comp_same, hw, one_smul]
  symm T T' := slotOp_adjoint m w w T T'

lemma norm_sq_slotOp (m : M) (a : Fin n → ℝ) {b : Fin n → ℝ} (hb : IsUnitVec b) (Z : Ten M n) :
    ‖slotOp m a b Z‖ ^ 2 = (∑ c, a c * a c) * ‖slotOp m b b Z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, slotOp_adjoint, slotOp_comp_same, real_inner_smul_right,
    ← (slotOp_isProj m hb).inner_self Z Z, real_inner_self_eq_norm_sq]

/-- For unit vectors, `‖P_a P_b Z‖ = |⟨a, b⟩| ‖P_b Z‖` at one slot. -/
lemma norm_slotOp_slotOp (m : M) {a b : Fin n → ℝ} (ha : IsUnitVec a) (hb : IsUnitVec b)
    (Z : Ten M n) :
    ‖slotOp m a a (slotOp m b b Z)‖ = |∑ c, a c * b c| * ‖slotOp m b b Z‖ := by
  rw [slotOp_comp_same, norm_smul, Real.norm_eq_abs]
  congr 1
  have h := norm_sq_slotOp m a hb Z
  rw [ha, one_mul] at h
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

/-! ## Pure tensors -/

/-- The pure tensor `⊗_m v_m`. -/
def pureT (v : M → Fin n → ℝ) : Ten M n := WithLp.toLp 2 fun ι => ∏ m, v m (ι m)

lemma pureT_apply (v : M → Fin n → ℝ) (ι : M → Fin n) : pureT v ι = ∏ m, v m (ι m) := rfl

lemma slotOp_pureT (m : M) (a b : Fin n → ℝ) (v : M → Fin n → ℝ) :
    slotOp m a b (pureT v) = (∑ c, b c * v m c) • pureT (Function.update v m a) := by
  ext ι
  rw [PiLp.smul_apply, smul_eq_mul, slotOp_apply]
  have h1 : ∀ c : Fin n, pureT v (Function.update ι m c) =
      v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := by
    intro c
    rw [pureT_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  have h2 : pureT (Function.update v m a) ι =
      a (ι m) * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := by
    rw [pureT_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  simp_rw [h1]
  rw [h2]
  have h3 : ∀ c : Fin n, b c * (v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m')) =
      b c * v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := fun c => by ring
  simp_rw [h3]
  rw [← Finset.sum_mul]
  ring

lemma inner_pureT (v v' : M → Fin n → ℝ) :
    ⟪pureT v, pureT v'⟫ = ∏ m, ∑ c, v m c * v' m c := by
  rw [inner_ten, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [pureT_apply, pureT_apply, Finset.prod_mul_distrib]

lemma norm_pureT {v : M → Fin n → ℝ} (hv : ∀ m, IsUnitVec (v m)) : ‖pureT v‖ = 1 := by
  have h : ‖pureT v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureT]
    exact Finset.prod_eq_one fun m _ => hv m
  have h0 : (0 : ℝ) ≤ ‖pureT v‖ := norm_nonneg _
  nlinarith

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Levels ====================

section

/-!
# The levels of the slots, and disjoint chunks of slots

Zhou, Suzuki, arXiv:2611.05813, §4.1: the tensor `ψ_j` has `S_j = Σ_{k ≤ h−j} K^k` slots, the first
one carrying the direction of block `j`, the next `K` that of block `j+1`, and so on. With
`sig K k = Σ_{l < k} K^l`, slot `r` has level `k` exactly when `sig K k ≤ r < sig K (k+1)`
(`slotLevel_sig_add`, `slotLevel_le`).

For `j < i`, `p ≥ 4` and `(t s) k' ≤ K`, the tensor `ψ_j^{⊗p}` contains `4 t s` pairwise disjoint
chunks of slots, each with `k' K^{l'}` slots of level `i + l'` for every `l' ≤ h − i`
(`chunkSlot`); this is the room used in the proof of Lemma 5.8 (p. 43), where the tensor contains
`ψ_i^{⊗N}` with `N = p K^{i−j} ≥ 4K`.
-/

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC

/-- `sig K k = Σ_{l < k} K^l`: the first slot of level `k`. -/
def sig (K k : ℕ) : ℕ := ∑ l ∈ Finset.range k, K ^ l

lemma sig_succ (K k : ℕ) : sig K (k + 1) = sig K k + K ^ k := Finset.sum_range_succ _ _

lemma sig_mono (K : ℕ) {k k' : ℕ} (h : k ≤ k') : sig K k ≤ sig K k' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma le_sig {K : ℕ} (hK : 1 ≤ K) (k : ℕ) : k ≤ sig K k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [sig_succ]
    have : 1 ≤ K ^ k := Nat.one_le_pow _ _ hK
    omega

/-- Slot `sig K k + c` with `c < K^k` has level `k`. -/
lemma slotLevel_sig_add {K : ℕ} (hK : 1 ≤ K) (k c : ℕ) (hc : c < K ^ k) :
    slotLevel K (sig K k + c) = k := by
  unfold slotLevel
  have h : (Finset.range (sig K k + c + 1)).filter
      (fun k' => ∑ l ∈ Finset.range (k' + 1), K ^ l ≤ sig K k + c) = Finset.range k := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      have h' : sig K (k' + 1) ≤ sig K k + c := h
      by_contra hk
      have h1 : sig K (k + 1) ≤ sig K (k' + 1) := sig_mono K (by omega)
      rw [sig_succ] at h1
      omega
    · intro hk
      refine ⟨?_, ?_⟩
      · have := le_sig hK k
        omega
      · have h1 : sig K (k' + 1) ≤ sig K k := sig_mono K (by omega)
        exact h1.trans (Nat.le_add_right _ _)
  rw [h, Finset.card_range]

/-- A slot before `sig K (k+1)` has level at most `k`. -/
lemma slotLevel_le {K : ℕ} (k r : ℕ) (hr : r < sig K (k + 1)) : slotLevel K r ≤ k := by
  unfold slotLevel
  have h : (Finset.range (r + 1)).filter (fun k' => ∑ l ∈ Finset.range (k' + 1), K ^ l ≤ r) ⊆
      Finset.range k := by
    intro k' hk'
    rw [Finset.mem_filter] at hk'
    have h' : sig K (k' + 1) ≤ r := hk'.2
    rw [Finset.mem_range]
    by_contra hk
    have h1 : sig K (k + 1) ≤ sig K (k' + 1) := sig_mono K (by omega)
    omega
  calc _ ≤ (Finset.range k).card := Finset.card_le_card h
    _ = k := Finset.card_range k

lemma S_eq_sig (n : ℕ) (j : Lvl n) : S n j = sig (KK n) (hh n - j + 1) := rfl

lemma one_le_KK (n : ℕ) : 1 ≤ KK n := by
  unfold KK QQ
  exact Nat.one_le_pow _ _ (Nat.one_le_two_pow)

lemma S_pos (n : ℕ) (j : Lvl n) : 0 < S n j := by
  rw [S_eq_sig]
  have := le_sig (one_le_KK n) (hh n - j + 1)
  omega

lemma four_le_deg {n : ℕ} (p : Deg n) : 4 ≤ p.1 := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter] at h
  exact h.2.1

/-- The level of a slot of `ψ_j^{⊗p}`. -/
noncomputable def lvl {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : ℕ :=
  (j : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j)

lemma lvl_le {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : lvl j p m ≤ hh n := by
  unfold lvl
  have h1 : (m : ℕ) % S n j < sig (KK n) (hh n - j + 1) := by
    rw [← S_eq_sig]
    exact Nat.mod_lt _ (S_pos n j)
  have h2 := slotLevel_le (hh n - j) _ h1
  have h3 : (j : ℕ) ≤ hh n := Nat.lt_succ_iff.1 j.2
  omega

lemma le_lvl {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : (j : ℕ) ≤ lvl j p m :=
  Nat.le_add_right _ _

/-! ## Chunks -/

section Chunks

variable {n : ℕ} {i j : Lvl n} (hji : j < i) (p : Deg n) {ts k' : ℕ} (hk : ts * k' ≤ KK n)

/-- The index set of one chunk: for each `l' ≤ h − i`, `k' K^{l'}` positions. -/
abbrev ChunkIdx (n : ℕ) (i : Lvl n) (k' : ℕ) := Σ l' : Fin (hh n - i + 1), Fin (k' * KK n ^ (l' : ℕ))

/-- The position inside one copy of `ψ_j` of an element of chunk `q`. -/
noncomputable def chunkPos (n : ℕ) (i j : Lvl n) {k' : ℕ} (q : ℕ) (z : ChunkIdx n i k') : ℕ :=
  sig (KK n) ((i : ℕ) - j + z.1) + (q * (k' * KK n ^ (z.1 : ℕ)) + z.2)

include hji hk in
lemma chunkPos_lt_pow {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') :
    q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < KK n ^ ((i : ℕ) - j + z.1) := by
  have hK := one_le_KK n
  have hji' : (j : ℕ) < i := hji
  have h1 : (z.2 : ℕ) < k' * KK n ^ (z.1 : ℕ) := z.2.2
  have h2 : q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < ts * (k' * KK n ^ (z.1 : ℕ)) := by
    calc q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < q * (k' * KK n ^ (z.1 : ℕ)) + k' * KK n ^ (z.1 : ℕ) :=
          Nat.add_lt_add_left h1 _
      _ = (q + 1) * (k' * KK n ^ (z.1 : ℕ)) := by ring
      _ ≤ ts * (k' * KK n ^ (z.1 : ℕ)) := Nat.mul_le_mul_right _ hq
  have h3 : ts * (k' * KK n ^ (z.1 : ℕ)) ≤ KK n ^ ((i : ℕ) - j + z.1) := by
    calc ts * (k' * KK n ^ (z.1 : ℕ)) = ts * k' * KK n ^ (z.1 : ℕ) := by ring
      _ ≤ KK n * KK n ^ (z.1 : ℕ) := Nat.mul_le_mul_right _ hk
      _ ≤ KK n ^ ((i : ℕ) - j) * KK n ^ (z.1 : ℕ) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = KK n ^ ((i : ℕ) - j + z.1) := (pow_add _ _ _).symm
  omega

include hji hk in
lemma chunkPos_lt {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') : chunkPos n i j q z < S n j := by
  have h1 := chunkPos_lt_pow hji hk hq z
  have h2 : sig (KK n) ((i : ℕ) - j + z.1 + 1) ≤ sig (KK n) (hh n - j + 1) := by
    refine sig_mono _ ?_
    have h3 : (z.1 : ℕ) < hh n - i + 1 := z.1.2
    have h4 : (j : ℕ) < i := hji
    have h5 : (i : ℕ) ≤ hh n := Nat.lt_succ_iff.1 i.2
    omega
  rw [sig_succ] at h2
  rw [S_eq_sig]
  unfold chunkPos
  omega

include hji hk in
lemma slotLevel_chunkPos {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') :
    slotLevel (KK n) (chunkPos n i j q z) = (i : ℕ) - j + z.1 :=
  slotLevel_sig_add (one_le_KK n) _ _ (chunkPos_lt_pow hji hk hq z)

/-- The slot of `ψ_j^{⊗p}` in copy `e < 4`, chunk `q`, at the index `z`. -/
noncomputable def chunkSlot (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') : Fin (p.1 * S n j) :=
  ⟨(e : ℕ) * S n j + chunkPos n i j q z, by
    have h1 := chunkPos_lt hji hk q.2 z
    have h2 : ((e : ℕ) + 1) * S n j ≤ p.1 * S n j :=
      Nat.mul_le_mul_right _ (by have := e.2; have := four_le_deg p; omega)
    have h3 : ((e : ℕ) + 1) * S n j = (e : ℕ) * S n j + S n j := by ring
    omega⟩

lemma chunkSlot_mod (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    ((chunkSlot hji p hk e q z : Fin (p.1 * S n j)) : ℕ) % S n j = chunkPos n i j q z := by
  show ((e : ℕ) * S n j + chunkPos n i j q z) % S n j = _
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (chunkPos_lt hji hk q.2 z)]

lemma chunkSlot_div (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    ((chunkSlot hji p hk e q z : Fin (p.1 * S n j)) : ℕ) / S n j = e := by
  show ((e : ℕ) * S n j + chunkPos n i j q z) / S n j = _
  have h1 := chunkPos_lt hji hk q.2 z
  refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
  have h3 : ((e : ℕ) + 1) * S n j = (e : ℕ) * S n j + S n j := by ring
  omega

/-- The level of a chunk slot. -/
lemma lvl_chunkSlot (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    lvl j p (chunkSlot hji p hk e q z) = (i : ℕ) + z.1 := by
  unfold lvl
  rw [chunkSlot_mod, slotLevel_chunkPos hji hk q.2 z]
  have h4 : (j : ℕ) < i := hji
  omega

/-- Different copies, chunks or indices give different slots. -/
lemma chunkSlot_injective {e e' : Fin (2 * 2)} {q q' : Fin ts} {z z' : ChunkIdx n i k'}
    (h : chunkSlot hji p hk e q z = chunkSlot hji p hk e' q' z') : e = e' ∧ q = q' ∧ z = z' := by
  have hd : (e : ℕ) = e' := by rw [← chunkSlot_div hji p hk e q z, h, chunkSlot_div]
  have hm : chunkPos n i j q z = chunkPos n i j q' z' := by
    rw [← chunkSlot_mod hji p hk e q z, h, chunkSlot_mod]
  have hl : (z.1 : ℕ) = z'.1 := by
    have h1 := slotLevel_chunkPos hji hk q.2 z
    have h2 := slotLevel_chunkPos hji hk q'.2 z'
    rw [hm] at h1
    omega
  obtain ⟨l', c⟩ := z
  obtain ⟨l'', c'⟩ := z'
  have hl' : l' = l'' := Fin.ext hl
  subst hl'
  unfold chunkPos at hm
  have hw : 0 < k' * KK n ^ (l' : ℕ) := lt_of_le_of_lt (Nat.zero_le _) c.2
  have hqc : q.1 * (k' * KK n ^ (l' : ℕ)) + c = q'.1 * (k' * KK n ^ (l' : ℕ)) + c' := by
    simpa using hm
  have hq1 : (q.1 * (k' * KK n ^ (l' : ℕ)) + c) / (k' * KK n ^ (l' : ℕ)) = q.1 := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    have := c.2
    have h3 : (q.1 + 1) * (k' * KK n ^ (l' : ℕ)) =
        q.1 * (k' * KK n ^ (l' : ℕ)) + k' * KK n ^ (l' : ℕ) := by ring
    omega
  have hq2 : (q'.1 * (k' * KK n ^ (l' : ℕ)) + c') / (k' * KK n ^ (l' : ℕ)) = q'.1 := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    have := c'.2
    have h3 : (q'.1 + 1) * (k' * KK n ^ (l' : ℕ)) =
        q'.1 * (k' * KK n ^ (l' : ℕ)) + k' * KK n ^ (l' : ℕ) := by ring
    omega
  have hqq : q.1 = q'.1 := by rw [← hq1, hqc, hq2]
  have hcc : (c : ℕ) = c' := by
    rw [hqq] at hqc
    omega
  exact ⟨Fin.ext hd, Fin.ext hqq, by rw [Fin.ext hcc]⟩

end Chunks

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Cutoff ====================

section

/-!
# The radial cutoff vanishes to second order at its zeros

Zhou, Suzuki, arXiv:2611.05813, footnote 2 (p. 24): `χ = 1` on `[0.7, 0.95]`, with support
`[0.65, 1]`. In the proof of Lemma 5.8 (p. 43) the source uses that the cutoff `C_j` is smooth and
nonnegative, so that its gradient vanishes at its zeros. Here the same conclusion is drawn from an
explicit bound: `χ(r) ≤ C (r − r₀)²` whenever `χ(r₀) = 0` (`chiCut_le_sq_of_zero`), which follows
from `e^{−1/t} ≤ 2t²`. No derivative of `χ` is needed.
-/

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC

lemma bumpRho_nonneg (t : ℝ) : 0 ≤ bumpRho t := by
  unfold bumpRho
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma bumpRho_of_nonpos {t : ℝ} (h : t ≤ 0) : bumpRho t = 0 := by
  unfold bumpRho
  rw [if_neg (not_lt.2 h)]

lemma bumpRho_pos {t : ℝ} (h : 0 < t) : 0 < bumpRho t := by
  unfold bumpRho
  rw [if_pos h]
  exact Real.exp_pos _

lemma bumpRho_le_sq {t : ℝ} (h : 0 < t) : bumpRho t ≤ 2 * t ^ 2 := by
  unfold bumpRho
  rw [if_pos h]
  have hx : 0 < 1 / t := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx.le
  have h2 : (1 / t) ^ 2 / 2 ≤ Real.exp (1 / t) := by nlinarith [sq_nonneg (1 / t)]
  have h3 : Real.exp (-1 / t) = (Real.exp (1 / t))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [h3, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (2 * t ^ 2)⁻¹ = (1 / t) ^ 2 / 2 := by
        field_simp
    _ ≤ _ := h2

/-- One factor of `χ`: `G(a) = ϱ(a) / (ϱ(a) + ϱ(1/20 − a))`. -/
noncomputable def Gcut (a : ℝ) : ℝ := bumpRho a / (bumpRho a + bumpRho (1 / 20 - a))

/-- The constant of the quadratic bound. -/
noncomputable def Cg : ℝ := 2 * Real.exp 40

lemma Cg_pos : 0 < Cg := by
  unfold Cg
  positivity

lemma Gcut_nonneg (a : ℝ) : 0 ≤ Gcut a :=
  div_nonneg (bumpRho_nonneg a) (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg _))

lemma Gcut_le_one (a : ℝ) : Gcut a ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (bumpRho_nonneg _))
    (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg _))

lemma Gcut_of_nonpos {a : ℝ} (h : a ≤ 0) : Gcut a = 0 := by
  unfold Gcut
  rw [bumpRho_of_nonpos h, zero_div]

lemma Gcut_pos {a : ℝ} (h : 0 < a) : 0 < Gcut a :=
  div_pos (bumpRho_pos h) (add_pos_of_pos_of_nonneg (bumpRho_pos h) (bumpRho_nonneg _))

lemma Gcut_le_sq {a : ℝ} (h : 0 ≤ a) : Gcut a ≤ Cg * a ^ 2 := by
  have he : (800 : ℝ) ≤ Real.exp 40 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 40)
    norm_num at this
    linarith
  rcases eq_or_lt_of_le h with h0 | hpos
  · rw [← h0, Gcut_of_nonpos le_rfl]
    simp
  by_cases hbig : (1 : ℝ) / 40 ≤ a
  · have h1 : (1 : ℝ) / 1600 ≤ a ^ 2 := by nlinarith
    have h2 : 1 ≤ Cg * a ^ 2 := by
      unfold Cg
      nlinarith [Real.exp_pos 40]
    exact (Gcut_le_one a).trans h2
  · have hb : (1 : ℝ) / 40 < 1 / 20 - a := by
      have := not_le.1 hbig
      linarith
    have hb0 : 0 < 1 / 20 - a := by linarith
    have hρb : Real.exp (-40) ≤ bumpRho (1 / 20 - a) := by
      unfold bumpRho
      rw [if_pos hb0]
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hb0]
      linarith
    have hden : 0 < bumpRho a + bumpRho (1 / 20 - a) :=
      add_pos_of_pos_of_nonneg (bumpRho_pos hpos) (bumpRho_nonneg _)
    unfold Gcut
    rw [div_le_iff₀ hden]
    have h1 := bumpRho_le_sq hpos
    have h2 : 1 ≤ Real.exp 40 * bumpRho (1 / 20 - a) := by
      have h3 : Real.exp 40 * Real.exp (-40) = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) = Real.exp 40 * Real.exp (-40) := h3.symm
        _ ≤ Real.exp 40 * bumpRho (1 / 20 - a) :=
            mul_le_mul_of_nonneg_left hρb (Real.exp_pos _).le
    have h4 : 0 ≤ a ^ 2 := sq_nonneg a
    have h5 : 0 ≤ Cg * a ^ 2 * bumpRho a :=
      mul_nonneg (mul_nonneg Cg_pos.le h4) (bumpRho_nonneg a)
    calc bumpRho a ≤ 2 * a ^ 2 := h1
      _ ≤ 2 * a ^ 2 * (Real.exp 40 * bumpRho (1 / 20 - a)) := le_mul_of_one_le_right (by positivity) h2
      _ = Cg * a ^ 2 * bumpRho (1 / 20 - a) := by unfold Cg; ring
      _ ≤ Cg * a ^ 2 * (bumpRho a + bumpRho (1 / 20 - a)) := by nlinarith

lemma chiCut_eq (r : ℝ) : chiCut r = Gcut (r - 0.65) * Gcut (1 - r) := by
  have e1 : (0.7 : ℝ) - r = 1 / 20 - (r - 0.65) := by norm_num; ring
  have e2 : r - (0.95 : ℝ) = 1 / 20 - (1 - r) := by norm_num; ring
  unfold chiCut Gcut
  rw [e1, e2]

lemma chiCut_nonneg (r : ℝ) : 0 ≤ chiCut r := by
  rw [chiCut_eq]
  exact mul_nonneg (Gcut_nonneg _) (Gcut_nonneg _)

lemma chiCut_le_one (r : ℝ) : chiCut r ≤ 1 := by
  rw [chiCut_eq]
  exact mul_le_one₀ (Gcut_le_one _) (Gcut_nonneg _) (Gcut_le_one _)

lemma chiCut_of_le {r : ℝ} (h : r ≤ 0.65) : chiCut r = 0 := by
  rw [chiCut_eq, Gcut_of_nonpos (by linarith), zero_mul]

/-- `χ(r) ≤ C (r − r₀)²` at a zero `r₀` of `χ`. -/
lemma chiCut_le_sq_of_zero {r₀ r : ℝ} (h0 : chiCut r₀ = 0) : chiCut r ≤ Cg * (r - r₀) ^ 2 := by
  rw [chiCut_eq] at h0
  have hCg := Cg_pos
  rcases mul_eq_zero.1 h0 with h | h
  · have hr0 : r₀ ≤ 0.65 := by
      by_contra hc
      exact (Gcut_pos (by linarith : (0 : ℝ) < r₀ - 0.65)).ne' h
    have h1 : chiCut r ≤ Gcut (r - 0.65) := by
      rw [chiCut_eq]
      exact mul_le_of_le_one_right (Gcut_nonneg _) (Gcut_le_one _)
    by_cases hr : r - 0.65 ≤ 0
    · rw [Gcut_of_nonpos hr] at h1
      exact h1.trans (by positivity)
    · have hr' : 0 ≤ r - 0.65 := (not_le.1 hr).le
      have h2 : (r - 0.65) ^ 2 ≤ (r - r₀) ^ 2 := pow_le_pow_left₀ hr' (by linarith) 2
      exact h1.trans ((Gcut_le_sq hr').trans (mul_le_mul_of_nonneg_left h2 hCg.le))
  · have hr0 : 1 ≤ r₀ := by
      by_contra hc
      exact (Gcut_pos (by linarith : (0 : ℝ) < 1 - r₀)).ne' h
    have h1 : chiCut r ≤ Gcut (1 - r) := by
      rw [chiCut_eq]
      exact mul_le_of_le_one_left (Gcut_nonneg _) (Gcut_le_one _)
    by_cases hr : 1 - r ≤ 0
    · rw [Gcut_of_nonpos hr] at h1
      exact h1.trans (by positivity)
    · have hr' : 0 ≤ 1 - r := (not_le.1 hr).le
      have h2 : (1 - r) ^ 2 ≤ (r - r₀) ^ 2 := by
        have h3 : (1 - r) ^ 2 ≤ (r₀ - r) ^ 2 := pow_le_pow_left₀ hr' (by linarith) 2
        have h4 : (r₀ - r) ^ 2 = (r - r₀) ^ 2 := by ring
        rw [← h4]
        exact h3
      exact h1.trans ((Gcut_le_sq hr').trans (mul_le_mul_of_nonneg_left h2 hCg.le))

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Feat ====================

section

/-!
# The features as pure tensors

Zhou, Suzuki, arXiv:2611.05813, §4.1 (15)–(16): the feature `Φ_{j,p}(x) = √n a_{j,p} C_j(x)
ψ_j(x)^{⊗p}` lives in block `(j, p)` of the coefficient space, where it is a multiple of the pure
tensor whose slot `m` carries the direction of the block of `x` at the level of `m`
(`blockProj_feat_self`).

* `quad_vanish`: if `‖Λ (T y')‖ ≤ C ‖y' − y‖²` near `y` for a continuous linear `Λ`, then `Λ`
  annihilates `T y` and every `D_v T (y)` (the derivative being `0` by convention when `T` is not
  differentiable at `y`). This replaces explicit formulas for the derivatives of the features.
* `feat_zero_of_Ccut`: at a zero of the cutoff, the feature and its derivatives vanish
  (first step of the proof of Lemma 5.8, p. 43).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-! ## Sums in Euclidean spaces -/

lemma inner_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ k, x k * x k := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]

lemma inner_eq_of_unit {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u v : F}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ = 1 - ‖v - u‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real v u
  rw [hu, hv, real_inner_comm] at h
  linarith

lemma norm_normalize_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : F}
    (hu : u ≠ 0) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2 * ‖v - u‖ / ‖u‖ := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : ‖v‖⁻¹ • v - ‖u‖⁻¹ • u = ‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  have h1 : ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ ≤ ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have e2 : ‖v‖⁻¹ - ‖u‖⁻¹ = (‖u‖ - ‖v‖) / (‖v‖ * ‖u‖) := inv_sub_inv hvn.ne' hun.ne'
    have h3 : |‖u‖ - ‖v‖| ≤ ‖v - u‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le v u
    rw [e2, abs_div, abs_of_pos (mul_pos hvn hun), div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos hvn hun) hun]
    nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos hvn hun).le]
  have h2 : ‖‖u‖⁻¹ • (v - u)‖ = ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [e]
  calc ‖‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (v - u)‖ + ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ := norm_add_le _ _
    _ ≤ ‖v - u‖ / ‖u‖ + ‖v - u‖ / ‖u‖ := by rw [h2]; linarith
    _ = 2 * ‖v - u‖ / ‖u‖ := by ring

variable {n : ℕ}

/-! ## Blocks and directions -/

lemma blk_apply (x : Point (dn n)) (l : Lvl n) (a : Fin n) :
    blk x l a = x (finProdFinEquiv (l, a)) := rfl

lemma blk_sub (x y : Point (dn n)) (l : Lvl n) : blk (x - y) l = blk x l - blk y l := by
  ext a
  show (x - y) (finProdFinEquiv (l, a)) = x (finProdFinEquiv (l, a)) - y (finProdFinEquiv (l, a))
  rfl

lemma norm_blk_le (x : Point (dn n)) (l : Lvl n) : ‖blk x l‖ ≤ ‖x‖ := by
  have h : ‖blk x l‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    have h1 : ∑ k : Fin (dn n), x k * x k =
        ∑ q : Lvl n × Fin n, x (finProdFinEquiv q) * x (finProdFinEquiv q) :=
      (Equiv.sum_comp finProdFinEquiv (fun k : Fin ((hh n + 1) * n) => x k * x k)).symm
    rw [h1, Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (f := fun l' : Lvl n => ∑ a, x (finProdFinEquiv (l', a)) * x (finProdFinEquiv (l', a)))
      (fun l' _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _) (Finset.mem_univ l)
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma norm_blk_sub_le (x y : Point (dn n)) (l : Lvl n) : ‖blk y l - blk x l‖ ≤ ‖y - x‖ := by
  rw [← blk_sub]
  exact norm_blk_le _ _

lemma norm_dir {x : Point (dn n)} {l : Lvl n} (h : blk x l ≠ 0) : ‖dir x l‖ = 1 := by
  unfold dir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma norm_dir_le (x : Point (dn n)) (l : Lvl n) : ‖dir x l‖ ≤ 1 := by
  by_cases h : blk x l = 0
  · unfold dir
    rw [h, smul_zero, norm_zero]
    exact zero_le_one
  · exact (norm_dir h).le

lemma norm_dir_sub_le {x y : Point (dn n)} {l : Lvl n} (hx : blk x l ≠ 0) (hy : blk y l ≠ 0) :
    ‖dir y l - dir x l‖ ≤ 2 * ‖y - x‖ / ‖blk x l‖ :=
  (norm_normalize_sub_le hx hy).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_blk_sub_le x y l) zero_le_two) (norm_nonneg _))

/-- The direction of level `l`, as a function of the coordinate. -/
noncomputable def uvec (x : Point (dn n)) (l : ℕ) : Fin n → ℝ := fun c => extendDirs (dir x) l c

lemma uvec_of_lt (x : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) (c : Fin n) :
    uvec x l c = dir x ⟨l, hl⟩ c := by
  unfold uvec extendDirs
  rw [dif_pos hl]

lemma sum_uvec_mul (x y : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) :
    ∑ c, uvec x l c * uvec y l c = ⟪dir x ⟨l, hl⟩, dir y ⟨l, hl⟩⟫ := by
  rw [inner_eq_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [uvec_of_lt x hl, uvec_of_lt y hl]

lemma uvec_isUnitVec (x : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) (hx : blk x ⟨l, hl⟩ ≠ 0) :
    IsUnitVec (uvec x l) := by
  unfold IsUnitVec
  rw [sum_uvec_mul x x hl, real_inner_self_eq_norm_sq, norm_dir hx, one_pow]

lemma sum_uvec_sq_le (x : Point (dn n)) (l : ℕ) : ∑ c, uvec x l c * uvec x l c ≤ 1 := by
  by_cases hl : l < hh n + 1
  · rw [sum_uvec_mul x x hl, real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (norm_dir_le _ _)
  · have h : ∀ c, uvec x l c = 0 := fun c => by
      unfold uvec extendDirs
      rw [dif_neg hl]
      rfl
    simp [h]

/-! ## The blocks of the coefficient space -/

/-- The component of a coefficient vector in block `(j, p)`. -/
noncomputable def blockProj (j : Lvl n) (p : Deg n) :
    Coef n →ₗ[ℝ] Ten (Fin (p.1 * S n j)) n where
  toFun X := WithLp.toLp 2 fun ι => X ⟨(j, p), ι⟩
  map_add' X Y := by
    ext ι
    simp
  map_smul' r X := by
    ext ι
    simp

lemma blockProj_apply (j : Lvl n) (p : Deg n) (X : Coef n) (ι : Fin (p.1 * S n j) → Fin n) :
    blockProj j p X ι = X ⟨(j, p), ι⟩ := rfl

/-- The directions carried by the slots of block `(j, p)` at the point `x`. -/
noncomputable def vfield (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    Fin (p.1 * S n j) → Fin n → ℝ := fun m => uvec x (lvl j p m)

/-- In its own block the feature is a multiple of a pure tensor. -/
lemma blockProj_feat_self (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    blockProj j p (feat j p x) =
      (Real.sqrt n * aa n j p * Ccut j x) • pureT (vfield j p x) := by
  ext ι
  rw [blockProj_apply, PiLp.smul_apply, smul_eq_mul, pureT_apply]
  simp [feat, tensorPow, vfield, uvec, lvl]

lemma blockProj_feat_ne {j j' : Lvl n} {p p' : Deg n} (h : (j', p') ≠ (j, p))
    (x : Point (dn n)) : blockProj j' p' (feat j p x) = 0 := by
  ext ι
  rw [blockProj_apply]
  simp [feat, h]

lemma inner_eq_sum_blocks (X Y : Coef n) :
    ⟪X, Y⟫ = ∑ b : Lvl n × Deg n, ⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫ := by
  rw [inner_eq_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_ten]
  rfl

lemma norm_sq_eq_sum_blocks (X : Coef n) :
    ‖X‖ ^ 2 = ∑ b : Lvl n × Deg n, ‖blockProj b.1 b.2 X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_blocks]
  exact Finset.sum_congr rfl fun b _ => real_inner_self_eq_norm_sq _

lemma norm_pureT_le_one {M : Type*} [Fintype M] [DecidableEq M] {v : M → Fin n → ℝ}
    (hv : ∀ m, ∑ c, v m c * v m c ≤ 1) : ‖pureT v‖ ≤ 1 := by
  have h : ‖pureT v‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureT]
    exact Finset.prod_le_one (fun m _ => Finset.sum_nonneg fun c _ => mul_self_nonneg _)
      (fun m _ => hv m)
  have h0 := norm_nonneg (pureT v)
  nlinarith

lemma norm_feat_le (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    ‖feat j p x‖ ≤ Real.sqrt n * |aa n j p| * |Ccut j x| := by
  have h1 : ‖feat j p x‖ ^ 2 = ‖blockProj j p (feat j p x)‖ ^ 2 := by
    rw [norm_sq_eq_sum_blocks]
    refine Finset.sum_eq_single (j, p) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [blockProj_feat_ne (j' := b.1) (p' := b.2) hb, norm_zero]
    simp
  have h2 : ‖blockProj j p (feat j p x)‖ ≤ Real.sqrt n * |aa n j p| * |Ccut j x| := by
    rw [blockProj_feat_self, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity)
      (norm_pureT_le_one fun m => sum_uvec_sq_le x _)
  have h3 : ‖feat j p x‖ ^ 2 ≤ (Real.sqrt n * |aa n j p| * |Ccut j x|) ^ 2 := by
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  exact le_of_sq_le_sq h3 (by positivity)

/-! ## The cutoff `C_j` -/

lemma Ccut_nonneg (j : Lvl n) (x : Point (dn n)) : 0 ≤ Ccut j x :=
  Finset.prod_nonneg fun _ _ => chiCut_nonneg _

lemma Ccut_le_factor (j : Lvl n) (x : Point (dn n)) {l : Lvl n} (hl : j ≤ l) :
    Ccut j x ≤ chiCut (‖blk x l‖ / Real.sqrt n) := by
  unfold Ccut
  have hm : l ∈ Finset.univ.filter (fun l' : Lvl n => j ≤ l') := by simp [hl]
  rw [← Finset.mul_prod_erase _ _ hm]
  exact mul_le_of_le_one_right (chiCut_nonneg _)
    (Finset.prod_le_one (fun _ _ => chiCut_nonneg _) (fun _ _ => chiCut_le_one _))

lemma factor_ne_zero_of_Ccut_ne {j : Lvl n} {x : Point (dn n)} (h : Ccut j x ≠ 0) {l : Lvl n}
    (hl : j ≤ l) : chiCut (‖blk x l‖ / Real.sqrt n) ≠ 0 := by
  intro h0
  apply h
  unfold Ccut
  exact Finset.prod_eq_zero
    (by simp [hl] : l ∈ Finset.univ.filter (fun l' : Lvl n => j ≤ l')) h0

lemma blk_ne_zero_of_Ccut_ne {j : Lvl n} {x : Point (dn n)} (h : Ccut j x ≠ 0) {l : Lvl n}
    (hl : j ≤ l) : blk x l ≠ 0 := by
  intro h0
  apply factor_ne_zero_of_Ccut_ne h hl
  rw [h0, norm_zero, zero_div]
  exact chiCut_of_le (by norm_num)

lemma Ccut_ne_of_le {i j : Lvl n} (hji : j ≤ i) {x : Point (dn n)} (h : Ccut j x ≠ 0) :
    Ccut i x ≠ 0 := by
  unfold Ccut
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  exact factor_ne_zero_of_Ccut_ne h (hji.trans (Finset.mem_filter.1 hl).2)

/-! ## Vanishing to second order -/

/-- If `Λ ∘ T` is of second order at `y`, then `Λ` annihilates `T y` and the derivatives of `T`
at `y`. -/
lemma quad_vanish {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E → F) (Λ : F →L[ℝ] G) (y : E) (C : ℝ)
    (h : ∀ᶠ y' in nhds y, ‖Λ (T y')‖ ≤ C * ‖y' - y‖ ^ 2) :
    Λ (T y) = 0 ∧ ∀ v, Λ (fderiv ℝ T y v) = 0 := by
  have h0 : Λ (T y) = 0 := by
    have h1 := h.self_of_nhds
    simpa using h1
  refine ⟨h0, fun v => ?_⟩
  by_cases hd : DifferentiableAt ℝ T y
  · have h1 : HasFDerivAt (⇑Λ ∘ T) (Λ.comp (fderiv ℝ T y)) y :=
      Λ.hasFDerivAt.comp y hd.hasFDerivAt
    have h2 : HasFDerivAt (⇑Λ ∘ T) (0 : E →L[ℝ] G) y := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hball : ∀ᶠ y' in nhds y, ‖y' - y‖ < ε / (|C| + 1) := by
        have hmem : Metric.ball y (ε / (|C| + 1)) ∈ nhds y :=
          Metric.ball_mem_nhds y (by positivity)
        filter_upwards [hmem] with y' hy'
        rwa [Metric.mem_ball, dist_eq_norm] at hy'
      filter_upwards [h, hball] with y' hy' hb
      show ‖Λ (T y') - Λ (T y) - 0‖ ≤ ε * ‖y' - y‖
      rw [h0, sub_zero, sub_zero]
      have e : (|C| + 1) * (ε / (|C| + 1)) = ε := by
        field_simp
      have h3 : |C| * ‖y' - y‖ ≤ ε := by
        calc |C| * ‖y' - y‖ ≤ (|C| + 1) * (ε / (|C| + 1)) :=
              mul_le_mul (by linarith) hb.le (norm_nonneg _) (by positivity)
          _ = ε := e
      calc ‖Λ (T y')‖ ≤ C * ‖y' - y‖ ^ 2 := hy'
        _ ≤ |C| * ‖y' - y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
        _ = |C| * ‖y' - y‖ * ‖y' - y‖ := by ring
        _ ≤ ε * ‖y' - y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have h3 := h1.unique h2
    have h4 := congrArg (fun L : E →L[ℝ] G => L v) h3
    simpa using h4
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

/-- At a zero of the cutoff `C_j` the feature `Φ_{j,p}` and its derivatives vanish. -/
lemma feat_zero_of_Ccut (j : Lvl n) (p : Deg n) {y : Point (dn n)} (hy : Ccut j y = 0) :
    feat j p y = 0 ∧ ∀ v, fderiv ℝ (feat j p) y v = 0 := by
  have hq := quad_vanish (feat j p) (ContinuousLinearMap.id ℝ (Coef n)) y
    (Real.sqrt n * |aa n j p| * (Cg / n)) (Filter.Eventually.of_forall fun y' => ?_)
  · simpa using hq
  rw [ContinuousLinearMap.id_apply]
  have h1 := norm_feat_le j p y'
  by_cases hn : n = 0
  · subst hn
    simp only [CharP.cast_eq_zero, Real.sqrt_zero, zero_mul] at h1 ⊢
    exact h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Ccut at hy
  obtain ⟨l, hl, hl0⟩ := Finset.prod_eq_zero_iff.1 hy
  have hjl : j ≤ l := (Finset.mem_filter.1 hl).2
  have h2 : Ccut j y' ≤ Cg / n * ‖y' - y‖ ^ 2 := by
    have h3 := (Ccut_le_factor j y' hjl).trans (chiCut_le_sq_of_zero hl0)
    have h4 : (‖blk y' l‖ / Real.sqrt n - ‖blk y l‖ / Real.sqrt n) ^ 2 ≤ ‖y' - y‖ ^ 2 / n := by
      rw [← sub_div, div_pow, Real.sq_sqrt hnpos.le]
      refine div_le_div_of_nonneg_right ?_ hnpos.le
      have h5 : |‖blk y' l‖ - ‖blk y l‖| ≤ ‖y' - y‖ :=
        (abs_norm_sub_norm_le _ _).trans (norm_blk_sub_le y y' l)
      have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      rwa [sq_abs] at h6
    calc Ccut j y' ≤ Cg * (‖blk y' l‖ / Real.sqrt n - ‖blk y l‖ / Real.sqrt n) ^ 2 := h3
      _ ≤ Cg * (‖y' - y‖ ^ 2 / n) := mul_le_mul_of_nonneg_left h4 Cg_pos.le
      _ = Cg / n * ‖y' - y‖ ^ 2 := by ring
  rw [abs_of_nonneg (Ccut_nonneg j y')] at h1
  calc ‖feat j p y'‖ ≤ Real.sqrt n * |aa n j p| * Ccut j y' := h1
    _ ≤ Real.sqrt n * |aa n j p| * (Cg / n * ‖y' - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Family.Smooth ====================

section

/-!
# Smoothness of the features (Lemmas 4.1 and 4.3)

Zhou, Suzuki, arXiv:2611.05813, §4.1–4.2: the cutoff `C_i` and the features `Φ_{i,p}` are smooth
functions of the point, and the field `H_i(x) = ⟨Ξ, Φ_i(x)⟩` is a linear function of the
coefficients with `⟨grad H_i(y), v⟩ = ⟨Ξ, D_v Φ_i(y)⟩` (Lemma 4.3).

The feature is smooth on the open set where the blocks `x_i, …, x_h` are nonzero, as a product of
smooth functions, and vanishes identically near a point with a zero block, because `χ = 0` on
`[0, 0.65]`.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-! ## The fixed smooth functions -/

lemma bumpRho_eq : bumpRho = expNegInvGlue := by
  funext t
  unfold bumpRho expNegInvGlue
  by_cases h : 0 < t
  · rw [if_pos h, if_neg (not_le.2 h)]
    congr 1
    rw [neg_div, one_div]
  · rw [if_neg h, if_pos (not_lt.1 h)]

lemma contDiff_bumpRho : ContDiff ℝ ∞ bumpRho := by
  rw [bumpRho_eq]
  exact expNegInvGlue.contDiff

lemma contDiff_Gcut : ContDiff ℝ ∞ Gcut := by
  have h : Gcut = fun a => bumpRho a / (bumpRho a + bumpRho (1 / 20 - a)) := rfl
  rw [h]
  refine ContDiff.div contDiff_bumpRho
    (contDiff_bumpRho.add (contDiff_bumpRho.comp (contDiff_const.sub contDiff_id))) fun a => ?_
  by_cases ha : 0 < a
  · exact (add_pos_of_pos_of_nonneg (bumpRho_pos ha) (bumpRho_nonneg _)).ne'
  · exact (add_pos_of_nonneg_of_pos (bumpRho_nonneg _)
      (bumpRho_pos (by linarith [not_lt.1 ha]))).ne'

lemma contDiff_chiCut : ContDiff ℝ ∞ chiCut := by
  have h : chiCut = fun r => Gcut (r - 0.65) * Gcut (1 - r) := funext chiCut_eq
  rw [h]
  exact (contDiff_Gcut.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_Gcut.comp (contDiff_const.sub contDiff_id))

variable {n : ℕ}

/-! ## Blocks, the cutoff and the directions -/

/-- `x ↦ x_l` as a continuous linear map. -/
noncomputable def blkL (l : Lvl n) : Point (dn n) →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => blk x l
      map_add' := fun x y => by
        ext a
        show (x + y) (finProdFinEquiv (l, a)) =
          x (finProdFinEquiv (l, a)) + y (finProdFinEquiv (l, a))
        rfl
      map_smul' := fun r x => by
        ext a
        show (r • x) (finProdFinEquiv (l, a)) = r * x (finProdFinEquiv (l, a))
        rfl }

lemma blkL_apply (l : Lvl n) (x : Point (dn n)) : blkL l x = blk x l := rfl

lemma contDiff_blk (l : Lvl n) : ContDiff ℝ ∞ fun x : Point (dn n) => blk x l :=
  (blkL l).contDiff

/-- Near a point with a zero block the cutoff of that block vanishes. -/
lemma eventually_chiCut_blk_eq_zero {x : Point (dn n)} {l : Lvl n} (h : blk x l = 0) :
    ∀ᶠ x' in nhds x, chiCut (‖blk x' l‖ / Real.sqrt n) = 0 := by
  by_cases hn : n = 0
  · subst hn
    refine Filter.Eventually.of_forall fun x' => ?_
    rw [Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact chiCut_of_le (by norm_num)
  · have hnpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hmem : Metric.ball x (0.65 * Real.sqrt n) ∈ nhds x :=
      Metric.ball_mem_nhds x (by positivity)
    filter_upwards [hmem] with x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have h1 := norm_blk_sub_le x x' l
    rw [h, sub_zero] at h1
    refine chiCut_of_le ?_
    rw [div_le_iff₀ hnpos]
    linarith

lemma contDiff_chiCut_blk (l : Lvl n) :
    ContDiff ℝ ∞ fun x : Point (dn n) => chiCut (‖blk x l‖ / Real.sqrt n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : blk x l = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_chiCut_blk_eq_zero h)
  · exact contDiff_chiCut.contDiffAt.comp x
      ((((contDiff_blk l).contDiffAt).norm ℝ h).div_const _)

/-- The cutoff `C_j` is smooth. -/
theorem contDiff_Ccut (j : Lvl n) : ContDiff ℝ ∞ (Ccut j) := by
  have h : Ccut j = fun x : Point (dn n) => ∏ l ∈ Finset.univ.filter (fun l : Lvl n => j ≤ l),
      chiCut (‖blk x l‖ / Real.sqrt n) := rfl
  rw [h]
  exact contDiff_prod fun l _ => contDiff_chiCut_blk l

/-- Near a point with a zero block of level `≥ j` the cutoff `C_j` vanishes. -/
lemma eventually_Ccut_eq_zero {j : Lvl n} {x : Point (dn n)} {l : Lvl n} (hl : j ≤ l)
    (h : blk x l = 0) : ∀ᶠ x' in nhds x, Ccut j x' = 0 := by
  filter_upwards [eventually_chiCut_blk_eq_zero h] with x' hx'
  exact le_antisymm ((Ccut_le_factor j x' hl).trans hx'.le) (Ccut_nonneg j x')

lemma contDiffAt_dir {x : Point (dn n)} {l : Lvl n} (h : blk x l ≠ 0) :
    ContDiffAt ℝ ∞ (fun x' : Point (dn n) => dir x' l) x := by
  have hb : ContDiffAt ℝ ∞ (fun x' : Point (dn n) => blk x' l) x := (contDiff_blk l).contDiffAt
  exact ((hb.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hb

/-! ## The features -/

/-- **Lemma 4.1 for the features.** `Φ_{i,p}` is smooth. -/
theorem contDiff_feat (i : Lvl n) (p : Deg n) : ContDiff ℝ ∞ (feat i p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ∀ l : Lvl n, i ≤ l → blk x l ≠ 0
  · rw [contDiffAt_euclidean]
    rintro ⟨⟨j', p'⟩, ι⟩
    by_cases hb : (j', p') = (i, p)
    · have hc : (fun x' : Point (dn n) => feat i p x' ⟨(j', p'), ι⟩) = fun x' =>
          Real.sqrt n * aa n j' p' * Ccut j' x' *
            ∏ m : Fin (p'.1 * S n j'), extendDirs (dir x')
              ((j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j')) (ι m) := by
        funext x'
        show (if (j', p') = (i, p) then _ else _) = _
        rw [if_pos hb]
        rfl
      rw [hc]
      have hji : j' = i := (Prod.ext_iff.1 hb).1
      refine (contDiffAt_const.mul (contDiff_Ccut j').contDiffAt).mul
        (contDiffAt_prod fun m _ => ?_)
      have hL : lvl j' p' m < hh n + 1 := Nat.lt_succ_of_le (lvl_le j' p' m)
      have hf : (fun x' : Point (dn n) => extendDirs (dir x')
          ((j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j')) (ι m)) =
          fun x' => dir x' ⟨lvl j' p' m, hL⟩ (ι m) := by
        funext x'
        unfold extendDirs
        rw [dif_pos (show (j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j') < hh n + 1 from hL)]
        rfl
      rw [hf]
      have hle : i ≤ (⟨lvl j' p' m, hL⟩ : Lvl n) := by
        rw [← hji]
        exact le_lvl j' p' m
      exact contDiffAt_euclidean.1 (contDiffAt_dir (hx _ hle)) (ι m)
    · have hc : (fun x' : Point (dn n) => feat i p x' ⟨(j', p'), ι⟩) = fun _ => 0 := by
        funext x'
        show (if (j', p') = (i, p) then _ else _) = _
        rw [if_neg hb]
      rw [hc]
      exact contDiffAt_const
  · obtain ⟨l, hl'⟩ := not_forall.1 hx
    obtain ⟨hl, h0'⟩ := Classical.not_imp.1 hl'
    have h0 : blk x l = 0 := not_not.1 h0'
    have hev : feat i p =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [eventually_Ccut_eq_zero hl h0] with x' hx'
      exact (feat_zero_of_Ccut i p hx').1
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma differentiable_feat (i : Lvl n) (p : Deg n) : Differentiable ℝ (feat i p) :=
  (contDiff_feat i p).differentiable (by simp)

theorem contDiff_featLevel (i : Lvl n) : ContDiff ℝ ∞ (featLevel i) := by
  have h : featLevel i = fun x : Point (dn n) => ∑ p : Deg n, feat i p x := rfl
  rw [h]
  exact ContDiff.sum fun p _ => contDiff_feat i p

lemma differentiable_featLevel (i : Lvl n) : Differentiable ℝ (featLevel i) :=
  (contDiff_featLevel i).differentiable (by simp)

lemma fderiv_featLevel (i : Lvl n) (y v : Point (dn n)) :
    fderiv ℝ (featLevel i) y v = ∑ p : Deg n, fderiv ℝ (feat i p) y v := by
  have h : featLevel i = fun x : Point (dn n) => ∑ p : Deg n, feat i p x := rfl
  rw [h, fderiv_fun_sum fun p _ => (differentiable_feat i p) y]
  simp

/-! ## The field -/

/-- **Lemma 4.3.** The field of level `i` is differentiable in the point, with
`⟨grad H_i(y), v⟩ = ⟨Ξ, D_v Φ_i(y)⟩`. -/
theorem inner_gradient_field (Ξ : Coef n) (i : Lvl n) (y v : Point (dn n)) :
    ⟪gradient (field Ξ i) y, v⟫ = ⟪Ξ, fderiv ℝ (featLevel i) y v⟫ := by
  have hΦ : HasFDerivAt (featLevel i) (fderiv ℝ (featLevel i) y) y :=
    (differentiable_featLevel i y).hasFDerivAt
  have hf : HasFDerivAt (field Ξ i) ((innerSL ℝ Ξ).comp (fderiv ℝ (featLevel i) y)) y :=
    (innerSL ℝ Ξ).hasFDerivAt.comp y hΦ
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply, hf.fderiv]
  rfl

lemma differentiable_field (Ξ : Coef n) (i : Lvl n) : Differentiable ℝ (field Ξ i) := fun y =>
  ((innerSL ℝ Ξ).hasFDerivAt.comp y
    (differentiable_featLevel i y).hasFDerivAt).differentiableAt

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Params ====================

section

/-!
# Asymptotics of the parameters

Zhou, Suzuki, arXiv:2611.05813, §4.1 and (61): `h = ⌊(log n)^{1/3}/32⌋`, `Q = 2^{h+1}`,
`P = Q^64`, `K = Q^74`. Everything is expressed through `t_n = (log n)^{1/3}`, which tends to
infinity: `exp(t/64) ≤ Q ≤ exp(t/32 + 1)` and `n^ε = exp(ε t³)`. Hence `h → ∞`, every fixed power
of `Q` is `n^{o(1)}`, so is `Q^{a(h+1)}`, and `Q` dominates every multiple of `log n`.
-/

open Filter
open scoped Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

noncomputable section

/-- `t_n = (log n)^{1/3}`. -/
def tt (n : ℕ) : ℝ := Real.log n ^ ((1 : ℝ) / 3)

lemma tt_nonneg (n : ℕ) : 0 ≤ tt n := Real.rpow_nonneg (Real.log_natCast_nonneg n) _

lemma tt_pow_three (n : ℕ) : tt n ^ 3 = Real.log n := by
  unfold tt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_natCast_nonneg n)]
  norm_num

lemma tendsto_tt : Tendsto tt atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma hh_eq (n : ℕ) : hh n = ⌊tt n / 32⌋₊ := rfl

lemma hh_le (n : ℕ) : (hh n : ℝ) ≤ tt n / 32 := by
  rw [hh_eq]
  exact Nat.floor_le (div_nonneg (tt_nonneg n) (by norm_num))

lemma lt_hh_add_one (n : ℕ) : tt n / 32 < (hh n : ℝ) + 1 := by
  rw [hh_eq]
  exact Nat.lt_floor_add_one _

lemma QQ_cast (n : ℕ) : (QQ n : ℝ) = 2 ^ (hh n + 1) := by simp [QQ]

lemma two_le_QQ (n : ℕ) : 2 ≤ QQ n := by
  unfold QQ
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (hh n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma QQ_pos (n : ℕ) : 0 < QQ n := lt_of_lt_of_le (by norm_num) (two_le_QQ n)

lemma hh_succ_le_QQ (n : ℕ) : hh n + 1 ≤ QQ n := by
  unfold QQ
  exact Nat.lt_two_pow_self.le

lemma two_pow_le_QQ {N n : ℕ} (h : N ≤ hh n) : 2 ^ (N + 1) ≤ QQ n := by
  unfold QQ
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

/-- `Q ≤ exp(t/32 + 1)`. -/
lemma QQ_le_exp (n : ℕ) : (QQ n : ℝ) ≤ Real.exp (tt n / 32 + 1) := by
  rw [QQ_cast]
  calc (2 : ℝ) ^ (hh n + 1) ≤ Real.exp 1 ^ (hh n + 1) :=
        pow_le_pow_left₀ (by norm_num) two_le_exp_one _
    _ = Real.exp (((hh n + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
    _ ≤ Real.exp (tt n / 32 + 1) := by
        apply Real.exp_le_exp.2
        push_cast
        linarith [hh_le n]

/-- `exp(t/64) ≤ Q`. -/
lemma exp_le_QQ (n : ℕ) : Real.exp (tt n / 64) ≤ QQ n := by
  rw [QQ_cast]
  calc Real.exp (tt n / 64) ≤ Real.exp (((hh n + 1 : ℕ) : ℝ) * (1 / 2)) := by
        apply Real.exp_le_exp.2
        push_cast
        linarith [lt_hh_add_one n]
    _ = Real.exp (1 / 2) ^ (hh n + 1) := Real.exp_nat_mul _ _
    _ ≤ 2 ^ (hh n + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _

/-- `n^ε = exp(ε t³)`. -/
lemma rpow_natCast_eq_exp {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    (n : ℝ) ^ ε = Real.exp (ε * tt n ^ 3) := by
  rw [tt_pow_three, Real.rpow_def_of_pos (by exact_mod_cast hn), mul_comm]

/-- `h → ∞`. -/
lemma eventually_le_hh (N : ℕ) : ∀ᶠ n in atTop, N ≤ hh n := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (32 * (N : ℝ))] with n hn
  rw [hh_eq]
  apply Nat.le_floor
  linarith

/-- Every fixed power of `Q` is `n^{o(1)}`. -/
lemma eventually_QQ_pow_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ a ≤ (n : ℝ) ^ ε := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 1 (2 * a / ε)),
    eventually_ge_atTop 1] with n ht hn
  have ht1 : 1 ≤ tt n := le_trans (le_max_left _ _) ht
  have ht2 : 2 * (a : ℝ) / ε ≤ tt n := le_trans (le_max_right _ _) ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ a ≤ Real.exp (tt n / 32 + 1) ^ a :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp ((a : ℝ) * (tt n / 32 + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ε * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        have h1 : (a : ℝ) * (tt n / 32 + 1) ≤ 2 * a * tt n := by nlinarith
        have h2 : 2 * (a : ℝ) ≤ ε * tt n := by
          rw [div_le_iff₀ hε] at ht2; linarith
        have h3 : 2 * (a : ℝ) * tt n ≤ ε * tt n * tt n :=
          mul_le_mul_of_nonneg_right h2 (tt_nonneg n)
        have h4 : 0 ≤ ε * tt n ^ 2 * (tt n - 1) :=
          mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (sub_nonneg.2 ht1)
        nlinarith

/-- `Q^{a(h+1)}` is `n^{o(1)}`. -/
lemma eventually_QQ_pow_hh_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ (a * (hh n + 1)) ≤ (n : ℝ) ^ ε := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 1 (4 * a / ε)),
    eventually_ge_atTop 1] with n ht hn
  have ht1 : 1 ≤ tt n := le_trans (le_max_left _ _) ht
  have ht2 : 4 * (a : ℝ) / ε ≤ tt n := le_trans (le_max_right _ _) ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hh1 : (hh n : ℝ) + 1 ≤ 2 * tt n := by linarith [hh_le n]
  have hh0 : (0 : ℝ) ≤ (hh n : ℝ) + 1 := by positivity
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ (a * (hh n + 1)) ≤ Real.exp (tt n / 32 + 1) ^ (a * (hh n + 1)) :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp (((a * (hh n + 1) : ℕ) : ℝ) * (tt n / 32 + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ε * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        push_cast
        have h0 : tt n / 32 + 1 ≤ 2 * tt n := by linarith
        have h1 : (a : ℝ) * ((hh n : ℝ) + 1) * (tt n / 32 + 1) ≤ a * (2 * tt n) * (2 * tt n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh1 ha) h0 (by linarith)
            (by positivity)
        have h2 : 4 * (a : ℝ) ≤ ε * tt n := by
          rw [div_le_iff₀ hε] at ht2; linarith
        have h3 : 4 * (a : ℝ) * tt n ^ 2 ≤ ε * tt n * tt n ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        nlinarith

/-- `Q` dominates every multiple of `log n`. -/
lemma eventually_mul_log_le_QQ (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (QQ n : ℝ) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 0 (256 ^ 4 * C))] with n ht
  have ht0 : 0 ≤ tt n := tt_nonneg n
  have ht2 : 256 ^ 4 * C ≤ tt n := le_trans (le_max_right _ _) ht
  have h1 : tt n / 256 + 1 ≤ Real.exp (tt n / 256) := Real.add_one_le_exp _
  have h2 : (tt n / 256) ^ 4 ≤ Real.exp (tt n / 256) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h3 : Real.exp (tt n / 256) ^ 4 = Real.exp (tt n / 64) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : C * tt n ^ 3 ≤ (tt n / 256) ^ 4 := by
    have h5 : C * tt n ^ 3 ≤ tt n / 256 ^ 4 * tt n ^ 3 :=
      mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by positivity)]; linarith)
        (by positivity)
    calc C * tt n ^ 3 ≤ tt n / 256 ^ 4 * tt n ^ 3 := h5
      _ = (tt n / 256) ^ 4 := by ring
  rw [← tt_pow_three]
  calc C * tt n ^ 3 ≤ (tt n / 256) ^ 4 := h4
    _ ≤ Real.exp (tt n / 64) := by rw [← h3]; exact h2
    _ ≤ QQ n := exp_le_QQ n

end

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Beta ====================

section

/-!
# A lower bound for the amplitudes `β_i`

Zhou, Suzuki, arXiv:2611.05813, (18) and Proposition 4.2 (3) (pp. 26–28): with
`β_0 = η_* λ` and `β_i = η_* λ (Σ_{j<i} D_j/β_j)^{-1}`, every `β_i`, `i ≤ h`, is at least `n^{-1/16}`
for all large `n`.

The recursion gives `s_{i+1} = s_i (1 + D_i/θ)` for `i ≥ 1`, where `s_i = Σ_{j<i} D_j/β_j` and
`θ = η_* λ`. Each `D_j` is at most `C_g Q^{458 + 296(h+1)}` (`DD_le`), so `β_i ≥ θ ρ^{-i}` with
`ρ = 2 C_g Q^{458 + 296(h+1)}/θ` (`beta_ge`), and `ρ^h/θ ≤ Q^{462(h+1)} Q^{296(h+1)²}`, where the
second factor is at most `n^{1/20}` because `Q^{(h+1)²} = 2^{(h+1)³}` and `(h+1)³ ≤ log n / 13824`
for large `n`.
-/

open Filter

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

/-- `Q^{296(h+1)²} ≤ n^{1/20}` for large `n`. -/
lemma eventually_QQ_pow_hh_sq_le :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ (296 * (hh n + 1) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop 96, eventually_ge_atTop 1] with n ht hn
  have ht0 := tt_nonneg n
  have hh1 : (hh n : ℝ) + 1 ≤ tt n / 24 := by linarith [hh_le n]
  have hq : tt n / 32 + 1 ≤ tt n / 24 := by linarith
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ (296 * (hh n + 1) ^ 2)
      ≤ Real.exp (tt n / 32 + 1) ^ (296 * (hh n + 1) ^ 2) :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp (((296 * (hh n + 1) ^ 2 : ℕ) : ℝ) * (tt n / 32 + 1)) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1 / 20 * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        push_cast
        have h1 : ((hh n : ℝ) + 1) ^ 2 ≤ (tt n / 24) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hh1 2
        have h2 : 296 * ((hh n : ℝ) + 1) ^ 2 * (tt n / 32 + 1) ≤
            296 * (tt n / 24) ^ 2 * (tt n / 24) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hq (by positivity)
            (by positivity)
        have h3 : 296 * (tt n / 24) ^ 2 * (tt n / 24) = 296 / 13824 * tt n ^ 3 := by ring
        have h4 : (0 : ℝ) ≤ tt n ^ 3 := by positivity
        nlinarith

/-- Every constant is eventually below `Q`. -/
lemma eventually_const_le_QQ (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ (QQ n : ℝ) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_le_hh N] with n hn
  have h1 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
  have h2 : ((2 ^ (N + 1) : ℕ) : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast two_pow_le_QQ hn
  push_cast at h2
  linarith

lemma sum_pow_le {K : ℝ} (hK : 2 ≤ K) (m : ℕ) : ∑ k ∈ Finset.range m, K ^ k ≤ K ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 ≤ K ^ m := by positivity
    nlinarith

lemma one_le_sum_pow {K : ℝ} (hK : 0 ≤ K) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ ∑ k ∈ Finset.range m, K ^ k := by
  have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.2 (by omega)
  have h1 := Finset.single_le_sum (f := fun k => K ^ k) (fun k _ => pow_nonneg hK k) h0
  simpa using h1

section Bounds

variable (n : ℕ)

lemma QQ_two_le : (2 : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast two_le_QQ n

lemma PP_cast : (PP n : ℝ) = (QQ n : ℝ) ^ 64 := by simp [PP]

lemma KK_cast : (KK n : ℝ) = (QQ n : ℝ) ^ 74 := by simp [KK]

lemma hh_succ_le_QQ_real : (hh n : ℝ) + 1 ≤ (QQ n : ℝ) := by
  exact_mod_cast hh_succ_le_QQ n

/-- The partial sums `Σ_{k<m} K^k`, `1 ≤ m ≤ h + 1`, lie between `1` and `Q^{74(h+1)}`. -/
lemma sumK_bounds {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ hh n + 1) :
    1 ≤ ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k ∧
      ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k ≤ (QQ n : ℝ) ^ (74 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hK : (2 : ℝ) ≤ (KK n : ℝ) := by
    rw [KK_cast]
    calc (2 : ℝ) ≤ (QQ n : ℝ) ^ 1 := by rw [pow_one]; exact hQ
      _ ≤ (QQ n : ℝ) ^ 74 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨one_le_sum_pow (by linarith) hm1, (sum_pow_le hK m).trans ?_⟩
  rw [KK_cast, ← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 74 hm)

/-- `0 < log(2 P S) ≤ Q^{65 + 74(h+1)}` and `0 < log(2P) ≤ Q^65`. -/
lemma log_bounds {Sr : ℝ} (hS1 : 1 ≤ Sr) (hS : Sr ≤ (QQ n : ℝ) ^ (74 * (hh n + 1))) :
    0 < Real.log (2 * PP n * Sr) ∧
      Real.log (2 * PP n * Sr) ≤ (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hP1 : (1 : ℝ) ≤ (PP n : ℝ) := by
    rw [PP_cast]
    exact one_le_pow₀ (by linarith)
  have h1 : (2 : ℝ) ≤ 2 * PP n * Sr := by nlinarith
  refine ⟨Real.log_pos (by linarith), ?_⟩
  calc Real.log (2 * PP n * Sr) ≤ 2 * PP n * Sr := Real.log_le_self (by linarith)
    _ ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 * (QQ n : ℝ) ^ (74 * (hh n + 1)) := by
        rw [PP_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hQ (by positivity)) hS (by linarith)
          (by positivity)
    _ = (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by ring

end Bounds

/-- `0 < D_j ≤ C_g Q^{458 + 296(h+1)}`. -/
lemma DD_le (c : Consts) (hCg : 1 ≤ c.Cg) (n j : ℕ) :
    0 < DD c n j ∧ DD c n j ≤ c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - j + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmh : m ≤ hh n + 1 := by omega
  obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ, Sr = ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨hS1, hS⟩ := sumK_bounds n hm1 hmh
  rw [← hSr] at hS1 hS
  obtain ⟨hL0, hL⟩ := log_bounds n hS1 hS
  have hP : (PP n : ℝ) ^ 5 = (QQ n : ℝ) ^ 320 := by rw [PP_cast, ← pow_mul]
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmQ : (m : ℝ) ≤ (QQ n : ℝ) := by
    have h1 : (m : ℝ) ≤ (hh n : ℝ) + 1 := by exact_mod_cast hmh
    linarith [hh_succ_le_QQ_real n]
  -- `√log(2P)`
  have hlogP := log_bounds n (le_refl (1 : ℝ)) (one_le_pow₀ hQ1)
  rw [mul_one] at hlogP
  have hsq0 : 0 < Real.sqrt (Real.log (2 * PP n)) := Real.sqrt_pos.2 hlogP.1
  have hsq : Real.sqrt (Real.log (2 * PP n)) ≤ (QQ n : ℝ) ^ 65 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : Real.log (2 * PP n) ≤ (QQ n : ℝ) ^ 65 := by
      have h2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * PP n)
      have h3 : 2 * (PP n : ℝ) ≤ (QQ n : ℝ) ^ 65 := by
        rw [PP_cast]
        calc 2 * (QQ n : ℝ) ^ 64 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 :=
              mul_le_mul_of_nonneg_right hQ (by positivity)
          _ = (QQ n : ℝ) ^ 65 := by ring
      linarith
    have h4 : (1 : ℝ) ≤ (QQ n : ℝ) ^ 65 := one_le_pow₀ hQ1
    calc Real.log (2 * PP n) ≤ (QQ n : ℝ) ^ 65 := h1
      _ = (QQ n : ℝ) ^ 65 * 1 := (mul_one _).symm
      _ ≤ (QQ n : ℝ) ^ 65 * (QQ n : ℝ) ^ 65 := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = ((QQ n : ℝ) ^ 65) ^ 2 := (sq _).symm
  have h100 : (100 : ℝ) ≤ (QQ n : ℝ) ^ 7 := by
    calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
      _ ≤ (QQ n : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hQ 7
  have hS3 : Sr ^ 3 ≤ ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hS 3
  have hDD : DD c n j = c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 *
      Sr ^ 3 * Real.log (2 * PP n * Sr) := by
    unfold DD epsG
    rw [hSr, hm]
    ring
  have hCg0 : 0 < c.Cg := by linarith
  rw [hDD, hP]
  constructor
  · have hS0 : 0 < Sr := by linarith
    positivity
  · calc c.Cg * (QQ n : ℝ) ^ 320 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 * Sr ^ 3 *
          Real.log (2 * PP n * Sr)
        ≤ c.Cg * (QQ n : ℝ) ^ 320 * (QQ n : ℝ) * (QQ n : ℝ) ^ 65 * (QQ n : ℝ) ^ 7 *
          ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 3 * (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by
          have hS0 : 0 ≤ Sr := by linarith
          gcongr
      _ = c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) := by ring

/-- The recursion for `β`: `β_i ≥ θ ρ^{-i}` when `1 + D_j/θ ≤ ρ` for every `j`. -/
lemma beta_ge (c : Consts) (n : ℕ) {θ ρ : ℝ} (hθ : θ = c.eta * lamN c n) (hθ0 : 0 < θ)
    (hD : ∀ j, 0 < DD c n j) (hρ : ∀ j, 1 + DD c n j / θ ≤ ρ) (i : ℕ) :
    θ / ρ ^ i ≤ beta c n i := by
  have hρ1 : 1 ≤ ρ := by
    have h1 := hρ 0
    have h2 : 0 ≤ DD c n 0 / θ := div_nonneg (hD 0).le hθ0.le
    linarith
  have hρ0 : 0 < ρ := by linarith
  have key : ∀ i : ℕ, 0 < (betaAux c n (i + 1)).2 ∧ (betaAux c n (i + 1)).2 ≤ ρ ^ (i + 1) ∧
      (betaAux c n (i + 1)).1 = θ / (betaAux c n (i + 1)).2 := by
    intro i
    induction i with
    | zero =>
      have e : betaAux c n 1 = (θ * (0 + DD c n 0 / θ)⁻¹, 0 + DD c n 0 / θ) := by
        rw [hθ]
        rfl
      rw [e]
      have h2 : 0 < DD c n 0 / θ := div_pos (hD 0) hθ0
      refine ⟨by simpa using h2, ?_, ?_⟩
      · rw [zero_add, pow_one]
        linarith [hρ 0]
      · exact (div_eq_mul_inv _ _).symm
    | succ i ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (betaAux c n (i + 1)).2 := ⟨_, rfl⟩
      rw [← hs] at ih1 ih2 ih3
      have e : betaAux c n (i + 1 + 1) =
          (θ * (s + DD c n (i + 1) / (betaAux c n (i + 1)).1)⁻¹,
            s + DD c n (i + 1) / (betaAux c n (i + 1)).1) := by
        rw [hθ, hs]
        rfl
      rw [e, ih3]
      have e2 : s + DD c n (i + 1) / (θ / s) = s * (1 + DD c n (i + 1) / θ) := by
        field_simp
      rw [e2]
      have h3 : 0 < 1 + DD c n (i + 1) / θ := by
        have := div_pos (hD (i + 1)) hθ0
        linarith
      refine ⟨mul_pos ih1 h3, ?_, ?_⟩
      · rw [pow_succ]
        exact mul_le_mul ih2 (hρ (i + 1)) h3.le (by positivity)
      · exact (div_eq_mul_inv _ _).symm
  cases i with
  | zero =>
    have e : beta c n 0 = θ := by
      rw [hθ]
      rfl
    rw [e, pow_zero, div_one]
  | succ i =>
    obtain ⟨h1, h2, h3⟩ := key i
    have e : beta c n (i + 1) = (betaAux c n (i + 1)).1 := rfl
    rw [e, h3]
    exact div_le_div_of_nonneg_left hθ0.le h1 h2

/-- **The amplitudes are at least `n^{-1/16}`** (Proposition 4.2 (3) of the source, for every
level). -/
theorem eventually_beta_ge (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i ≤ hh n → (n : ℝ) ^ (-((1 : ℝ) / 16)) ≤ beta c n i := by
  filter_upwards [eventually_QQ_pow_hh_sq_le,
    eventually_QQ_pow_hh_le 462 (by norm_num : (0 : ℝ) < 1 / 100),
    eventually_const_le_QQ (2 * c.Cg), eventually_const_le_QQ (1 / (c.eta * c.lam)),
    eventually_ge_atTop 1] with n hsq hlin hA1 hA2 hn i hi
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = hh n + 1 := ⟨_, rfl⟩
  rw [← hH] at hsq hlin
  have hHQ : (H : ℝ) ≤ (QQ n : ℝ) := by
    rw [hH]
    push_cast
    exact hh_succ_le_QQ_real n
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    rw [hH]
    push_cast
    have : (0 : ℝ) ≤ (hh n : ℝ) := Nat.cast_nonneg _
    linarith
  -- `θ` and `1/θ ≤ Q³`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = c.eta * lamN c n := ⟨_, rfl⟩
  have hθe : θ = c.eta * c.lam / (H : ℝ) ^ 2 := by
    rw [hθ, hH]
    unfold lamN
    push_cast
    ring
  have hel : 0 < c.eta * c.lam := mul_pos hη hlam
  have hθ0 : 0 < θ := by
    rw [hθe]
    positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθe, div_le_one (by positivity)]
    have h1 : c.eta * c.lam ≤ 1 := by
      have h3 := mul_le_mul hη1 hlam1 hlam.le zero_le_one
      linarith
    have h2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := one_le_pow₀ hH1
    linarith
  have hθinv : 1 / θ ≤ (QQ n : ℝ) ^ 3 := by
    have e : 1 / θ = 1 / (c.eta * c.lam) * (H : ℝ) ^ 2 := by
      rw [hθe]
      field_simp
    rw [e]
    calc 1 / (c.eta * c.lam) * (H : ℝ) ^ 2 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 2 :=
          mul_le_mul hA2 (pow_le_pow_left₀ (by linarith) hHQ 2) (by positivity) (by linarith)
      _ = (QQ n : ℝ) ^ 3 := by ring
  -- `ρ`
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 458 + 296 * H := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = 2 * c.Cg * (QQ n : ℝ) ^ E / θ := ⟨_, rfl⟩
  have hD := fun j => DD_le c hCg n j
  rw [← hH, ← hE] at hD
  have hQE : (1 : ℝ) ≤ (QQ n : ℝ) ^ E := one_le_pow₀ hQ1
  have hρ : ∀ j, 1 + DD c n j / θ ≤ ρ := by
    intro j
    have h1 : DD c n j / θ ≤ c.Cg * (QQ n : ℝ) ^ E / θ :=
      div_le_div_of_nonneg_right (hD j).2 hθ0.le
    have h2 : 1 ≤ c.Cg * (QQ n : ℝ) ^ E / θ := by
      rw [le_div_iff₀ hθ0]
      have h3 := one_le_mul_of_one_le_of_one_le hCg hQE
      linarith
    rw [hρd]
    have e : 2 * c.Cg * (QQ n : ℝ) ^ E / θ =
        c.Cg * (QQ n : ℝ) ^ E / θ + c.Cg * (QQ n : ℝ) ^ E / θ := by ring
    rw [e]
    linarith
  have hρ1 : 1 ≤ ρ := by
    have h1 := hρ 0
    have h2 : 0 ≤ DD c n 0 / θ := div_nonneg (hD 0).1.le hθ0.le
    linarith
  have hρle : ρ ≤ (QQ n : ℝ) ^ (E + 4) := by
    rw [hρd, div_eq_mul_one_div]
    calc 2 * c.Cg * (QQ n : ℝ) ^ E * (1 / θ) ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ E * (QQ n : ℝ) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA1 (by positivity)) hθinv
            (by positivity) (by positivity)
      _ = (QQ n : ℝ) ^ (E + 4) := by ring
  -- `ρ^i / θ ≤ n^{1/16}`
  have hiH : i + 1 ≤ H := by omega
  have hbig : ρ ^ i * (1 / θ) ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := by
    calc ρ ^ i * (1 / θ) ≤ ((QQ n : ℝ) ^ (E + 4)) ^ i * (QQ n : ℝ) ^ (E + 4) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hρle i)
            (hθinv.trans (pow_le_pow_right₀ hQ1 (by omega))) (by positivity) (by positivity)
      _ = (QQ n : ℝ) ^ ((E + 4) * (i + 1)) := by ring
      _ ≤ (QQ n : ℝ) ^ ((E + 4) * H) := pow_le_pow_right₀ hQ1 (Nat.mul_le_mul_left _ hiH)
      _ = (QQ n : ℝ) ^ (462 * H) * (QQ n : ℝ) ^ (296 * H ^ 2) := by
          rw [hE, ← pow_add]
          congr 1
          ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 20) :=
          mul_le_mul hlin hsq (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 100 + 1 / 20) := (Real.rpow_add hn0 _ _).symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hb := beta_ge c n hθ hθ0 (fun j => (hD j).1) hρ i
  refine le_trans ?_ hb
  rw [Real.rpow_neg hn0.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : ρ ^ i * (1 / θ) * θ = ρ ^ i := by
    field_simp
  have h6 := mul_le_mul_of_nonneg_right hbig hθ0.le
  rw [h5] at h6
  linarith

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Gate.Cuts ====================

section

/-!
# The fixed cutoff functions of the gate (footnotes 2–5) and the sign of the parameters

Zhou, Suzuki, arXiv:2611.05813, §4.1, footnotes 2–5 (pp. 24–25): the radial cutoff `χ`, the odd
truncation `phi`, the gate's radial cutoff `J` and the energy-error cutoff `g` are all built from
`ϱ(t) = e^{-1/t}` through the ratio `G(a, b) = ϱ(a) / (ϱ(a) + ϱ(b))`. This file records where they
vanish, where they equal one, and that they are smooth. It also records `τ > 0` and `β_i > 0`.
-/

open scoped ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor

/-! ## The ratio `G(a, b)` -/

/-- `G(a, b) = ϱ(a) / (ϱ(a) + ϱ(b))`, the common form of the factors of `χ`, `J`, `g` and of the
integrand of `phi`. -/
noncomputable def G2 (a b : ℝ) : ℝ := bumpRho a / (bumpRho a + bumpRho b)

lemma G2_nonneg (a b : ℝ) : 0 ≤ G2 a b :=
  div_nonneg (bumpRho_nonneg a) (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg b))

lemma G2_le_one (a b : ℝ) : G2 a b ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (bumpRho_nonneg b))
    (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg b))

lemma G2_of_nonpos {a : ℝ} (h : a ≤ 0) (b : ℝ) : G2 a b = 0 := by
  unfold G2
  rw [bumpRho_of_nonpos h, zero_div]

lemma G2_eq_one {a b : ℝ} (ha : 0 < a) (hb : b ≤ 0) : G2 a b = 1 := by
  unfold G2
  rw [bumpRho_of_nonpos hb, add_zero, div_self (bumpRho_pos ha).ne']

lemma G2_den_pos {a b : ℝ} (h : 0 < a + b) : 0 < bumpRho a + bumpRho b := by
  by_cases ha : 0 < a
  · exact add_pos_of_pos_of_nonneg (bumpRho_pos ha) (bumpRho_nonneg b)
  · exact add_pos_of_nonneg_of_pos (bumpRho_nonneg a) (bumpRho_pos (by linarith [not_lt.1 ha]))

lemma contDiffAt_G2 {f g : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ ∞ f r) (hg : ContDiffAt ℝ ∞ g r)
    (h : 0 < f r + g r) : ContDiffAt ℝ ∞ (fun s => G2 (f s) (g s)) r := by
  have hf' : ContDiffAt ℝ ∞ (fun s => bumpRho (f s)) r := contDiff_bumpRho.contDiffAt.comp r hf
  have hg' : ContDiffAt ℝ ∞ (fun s => bumpRho (g s)) r := contDiff_bumpRho.contDiffAt.comp r hg
  exact hf'.div (hf'.add hg') (G2_den_pos h).ne'

lemma contDiff_G2 {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ r, 0 < f r + g r) : ContDiff ℝ ∞ fun s => G2 (f s) (g s) :=
  contDiff_iff_contDiffAt.2 fun r => contDiffAt_G2 hf.contDiffAt hg.contDiffAt (h r)

/-! ## The gate's radial cutoff `J` and the cutoff `χ` -/

lemma Jcut_eq (r : ℝ) : Jcut r = G2 (r - 0.725) (0.75 - r) * G2 (0.925 - r) (r - 0.9) := rfl

lemma Jcut_nonneg (r : ℝ) : 0 ≤ Jcut r := by
  rw [Jcut_eq]
  exact mul_nonneg (G2_nonneg _ _) (G2_nonneg _ _)

lemma Jcut_le_one (r : ℝ) : Jcut r ≤ 1 := by
  rw [Jcut_eq]
  exact mul_le_one₀ (G2_le_one _ _) (G2_nonneg _ _) (G2_le_one _ _)

lemma Jcut_of_le {r : ℝ} (h : r ≤ 0.725) : Jcut r = 0 := by
  rw [Jcut_eq, G2_of_nonpos (by linarith), zero_mul]

/-- `J` is supported in `(0.725, 0.925)`. -/
lemma Jcut_ne_zero_imp {r : ℝ} (h : Jcut r ≠ 0) : 0.725 < r ∧ r < 0.925 := by
  rw [Jcut_eq] at h
  constructor
  · by_contra hc
    exact h (by rw [G2_of_nonpos (by linarith [not_lt.1 hc]), zero_mul])
  · by_contra hc
    exact h (by rw [G2_of_nonpos (a := 0.925 - r) (by linarith [not_lt.1 hc]), mul_zero])

lemma contDiff_Jcut : ContDiff ℝ ∞ Jcut := by
  have h : Jcut = fun r => G2 (r - 0.725) (0.75 - r) * G2 (0.925 - r) (r - 0.9) := rfl
  rw [h]
  exact (contDiff_G2 (f := fun r : ℝ => r - 0.725) (g := fun r : ℝ => 0.75 - r)
      (contDiff_id.sub contDiff_const) (contDiff_const.sub contDiff_id)
      (fun r => by show (0 : ℝ) < r - 0.725 + (0.75 - r); linarith)).mul
    (contDiff_G2 (f := fun r : ℝ => 0.925 - r) (g := fun r : ℝ => r - 0.9)
      (contDiff_const.sub contDiff_id) (contDiff_id.sub contDiff_const)
      (fun r => by show (0 : ℝ) < 0.925 - r + (r - 0.9); linarith))

/-- `χ = 1` on `[0.7, 0.95]`. -/
lemma chiCut_eq_one {r : ℝ} (h1 : 0.7 ≤ r) (h2 : r ≤ 0.95) : chiCut r = 1 := by
  unfold chiCut
  rw [bumpRho_of_nonpos (by linarith : (0.7 : ℝ) - r ≤ 0),
    bumpRho_of_nonpos (by linarith : r - (0.95 : ℝ) ≤ 0), add_zero, add_zero,
    div_self (bumpRho_pos (by linarith : (0 : ℝ) < r - 0.65)).ne',
    div_self (bumpRho_pos (by linarith : (0 : ℝ) < 1 - r)).ne', mul_one]

/-! ## The energy-error cutoff `g` -/

lemma gCut_eq (t : ℝ) : gCut t = G2 (1 - t) (t - 1 / 2) := rfl

lemma gCut_nonneg (t : ℝ) : 0 ≤ gCut t := G2_nonneg _ _

lemma gCut_le_one (t : ℝ) : gCut t ≤ 1 := G2_le_one _ _

/-- `g` vanishes on `[1, ∞)`. -/
lemma lt_one_of_gCut_ne_zero {t : ℝ} (h : gCut t ≠ 0) : t < 1 := by
  by_contra hc
  exact h (G2_of_nonpos (by linarith [not_lt.1 hc]) _)

/-- `g = 1` on `(-∞, 1/2]`. -/
lemma gCut_eq_one {t : ℝ} (h : t ≤ 1 / 2) : gCut t = 1 :=
  G2_eq_one (by linarith) (by linarith)

lemma contDiff_gCut : ContDiff ℝ ∞ gCut := by
  have h : gCut = fun t => G2 (1 - t) (t - 1 / 2) := rfl
  rw [h]
  exact contDiff_G2 (f := fun t : ℝ => 1 - t) (g := fun t : ℝ => t - 1 / 2)
    (contDiff_const.sub contDiff_id) (contDiff_id.sub contDiff_const)
    (fun t => by show (0 : ℝ) < 1 - t + (t - 1 / 2); linarith)

/-! ## The truncation `phi` and the energy truncation `U_i` -/

/-- The integrand of `phi`. -/
noncomputable def phiD (s : ℝ) : ℝ := G2 (2 - |s|) (|s| - 1)

lemma contDiff_phiD : ContDiff ℝ ∞ phiD := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : |s| < 1
  · have hev : phiD =ᶠ[nhds s] fun _ => 1 := by
      have hopen : IsOpen {u : ℝ | |u| < 1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hs] with u hu
      have hu' : |u| < 1 := hu
      exact G2_eq_one (by linarith) (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs (by simp)
    have habs : ContDiffAt ℝ ∞ (fun u : ℝ => |u|) s := contDiffAt_abs hs0
    exact contDiffAt_G2 (f := fun u : ℝ => 2 - |u|) (g := fun u : ℝ => |u| - 1)
      (contDiffAt_const.sub habs) (habs.sub contDiffAt_const)
      (by show (0 : ℝ) < 2 - |s| + (|s| - 1); linarith)

lemma hasDerivAt_phiTrunc (t : ℝ) : HasDerivAt phiTrunc (phiD t) t := by
  have hc : Continuous phiD := contDiff_phiD.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- `phi` is smooth. -/
lemma contDiff_phiTrunc : ContDiff ℝ ∞ phiTrunc := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_phiTrunc t).differentiableAt, ?_⟩
  have hd : deriv phiTrunc = phiD := funext fun t => (hasDerivAt_phiTrunc t).deriv
  rw [hd]
  exact contDiff_phiD

/-- `U_i` is smooth. -/
lemma contDiff_Ucut (c : Consts) (n i : ℕ) : ContDiff ℝ ∞ (Ucut c n i) := by
  have h : Ucut c n i = fun s : ℝ => (n : ℝ) * beta c n i ^ 2 / lamN c n *
      phiTrunc (lamN c n * s / ((n : ℝ) * beta c n i)) := rfl
  rw [h]
  exact contDiff_const.mul (contDiff_phiTrunc.comp ((contDiff_const.mul contDiff_id).div_const _))

/-! ## The sign of the parameters -/

lemma one_le_PP (n : ℕ) : (1 : ℝ) ≤ (PP n : ℝ) := by
  have h : 1 ≤ QQ n ^ 64 := Nat.one_le_pow _ _ (QQ_pos n)
  exact_mod_cast h

lemma tau_pos (n : ℕ) : 0 < tau n := by
  unfold tau
  have h : 0 < Real.log (2 * PP n) := Real.log_pos (by linarith [one_le_PP n])
  positivity

/-- `β_i > 0`. -/
lemma beta_pos (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hlam : 0 < c.lam) (n i : ℕ) :
    0 < beta c n i := by
  have hθ0 : 0 < c.eta * lamN c n := mul_pos hη (div_pos hlam (by positivity))
  have hD : ∀ j, 0 < DD c n j := fun j => (DD_le c hCg n j).1
  have hρ : ∀ j, 1 + DD c n j / (c.eta * lamN c n) ≤
      1 + c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) / (c.eta * lamN c n) := fun j => by
    have h1 := div_le_div_of_nonneg_right (DD_le c hCg n j).2 hθ0.le
    linarith
  have hρ0 : 0 < 1 + c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) / (c.eta * lamN c n) := by
    have h1 := hρ 0
    have h2 := div_pos (hD 0) hθ0
    linarith
  exact lt_of_lt_of_le (div_pos hθ0 (pow_pos hρ0 i)) (beta_ge c n rfl hθ0 hD hρ i)

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Degs ====================

section

/-!
# The degree set and the amplitudes `a_{i,p}`

Zhou, Suzuki, arXiv:2611.05813, (14) and (61) (pp. 24, 56): the degree set `{4, 6, …, P}` is
nonempty, its elements lie in `[4, P]`, and `a_{i,p} ≥ Q^{-(322 + 222(h+1))}`.
-/

open Filter

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

lemma four_mem_degs (n : ℕ) : 4 ∈ degs n := by
  unfold degs
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, le_refl 4, ⟨2, rfl⟩⟩
  have h : 2 ^ 64 ≤ PP n := by
    unfold PP
    exact Nat.pow_le_pow_left (two_le_QQ n) 64
  have h4 : (4 : ℕ) ≤ 2 ^ 64 := by norm_num
  omega

instance degNonempty (n : ℕ) : Nonempty (Deg n) := ⟨⟨4, four_mem_degs n⟩⟩

lemma deg_bounds {n : ℕ} (p : Deg n) : 4 ≤ p.1 ∧ p.1 ≤ PP n := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.2.1, by omega⟩

/-- `a_{i,p} ≥ Q^{-(322 + 222(h+1))}`. -/
lemma aa_ge (n : ℕ) (i : Lvl n) (p : Deg n) :
    1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ aa n i p := by
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - i + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmh : m ≤ hh n + 1 := by omega
  have hScast : (S n i : ℝ) = ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k := by
    unfold S
    rw [hm]
    push_cast
    rfl
  obtain ⟨hS1, hS⟩ := sumK_bounds n hm1 hmh
  rw [← hScast] at hS1 hS
  obtain ⟨hL0, hL⟩ := log_bounds n hS1 hS
  obtain ⟨hp4, hpP⟩ := deg_bounds p
  have hp0 : (0 : ℝ) < (p.1 : ℝ) := by
    have : (4 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp4
    linarith
  have hpQ : (p.1 : ℝ) ≤ (QQ n : ℝ) ^ 64 := by
    rw [← PP_cast]
    exact_mod_cast hpP
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmQ : (m : ℝ) ≤ (QQ n : ℝ) := by
    have h1 : (m : ℝ) ≤ (hh n : ℝ) + 1 := by exact_mod_cast hmh
    linarith [hh_succ_le_QQ_real n]
  have hY1 : (1 : ℝ) ≤ (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := one_le_pow₀ hQ1
  have hprod : (m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i) ≤
      (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
    calc (m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)
        ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) :=
          mul_le_mul hmQ hL hL0.le (by linarith)
      _ = (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by ring
  have hsq0 : 0 < Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)) :=
    Real.sqrt_pos.2 (mul_pos (by linarith) hL0)
  have hsq : Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)) ≤
      (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hS0 : (0 : ℝ) < (S n i : ℝ) := by linarith
  unfold aa
  rw [← hm]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (p.1 : ℝ) ^ 4 * (S n i : ℝ) ^ 2 *
        Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i))
      ≤ ((QQ n : ℝ) ^ 64) ^ 4 * ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 2 *
          (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
        gcongr
    _ = (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) := by ring

/-- `min_p a_{i,p} ≥ Q^{-(322 + 222(h+1))}`. -/
lemma aMin_ge (n : ℕ) (i : Lvl n) :
    1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ aMin n i :=
  le_ciInf fun p => aa_ge n i p

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Gate.Smooth ====================

section

/-!
# Smoothness of the gates and of the prefix potentials (Lemma 4.1)

Zhou, Suzuki, arXiv:2611.05813, §4.1, Lemma 4.1 (p. 25): the gates `G_i`, the gate products `A_i`
and the potentials `V_i` are smooth. Here they are shown to be smooth jointly in the coefficient
vector and the point, which gives at once the smoothness in the point for fixed coefficients and
the Borel measurability of the gradient as a function of both.

The radial factors `J(‖x_j‖/√n)` are smooth because `J` vanishes near `0`; the logarithm in the
gate is applied to a sum of hyperbolic cosines, which is positive.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Radial functions of one block -/

/-- A function vanishing on `(-∞, r₀]`, `r₀ > 0`, composed with `x ↦ ‖x_l‖/√n` vanishes near a
point whose block `l` is zero. -/
lemma eventually_radial_eq_zero {f : ℝ → ℝ} {r0 : ℝ} (hr0 : 0 < r0)
    (h0 : ∀ r, r ≤ r0 → f r = 0) {x : Point (dn n)} {l : Lvl n} (h : blk x l = 0) :
    ∀ᶠ x' in nhds x, f (‖blk x' l‖ / Real.sqrt n) = 0 := by
  by_cases hn : n = 0
  · subst hn
    refine Filter.Eventually.of_forall fun x' => ?_
    rw [Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact h0 0 hr0.le
  · have hnpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hmem : Metric.ball x (r0 * Real.sqrt n) ∈ nhds x :=
      Metric.ball_mem_nhds x (by positivity)
    filter_upwards [hmem] with x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have h1 := norm_blk_sub_le x x' l
    rw [h, sub_zero] at h1
    refine h0 _ ?_
    rw [div_le_iff₀ hnpos]
    linarith

lemma contDiff_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r0 : ℝ} (hr0 : 0 < r0)
    (h0 : ∀ r, r ≤ r0 → f r = 0) (l : Lvl n) :
    ContDiff ℝ ∞ fun x : Point (dn n) => f (‖blk x l‖ / Real.sqrt n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : blk x l = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_radial_eq_zero hr0 h0 h)
  · exact hf.contDiffAt.comp x ((((contDiff_blk l).contDiffAt).norm ℝ h).div_const _)

/-! ## Fields and energies, jointly in `(Ξ, x)` -/

lemma contDiff_fieldp_joint (j : Lvl n) (p : Deg n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => fieldp z.1 j p z.2 := by
  have h : (fun z : Coef n × Point (dn n) => fieldp z.1 j p z.2) =
      fun z => ⟪z.1, feat j p z.2⟫ := rfl
  rw [h]
  exact contDiff_fst.inner ℝ ((contDiff_feat j p).comp contDiff_snd)

lemma contDiff_field_joint (j : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => field z.1 j z.2 := by
  have h : (fun z : Coef n × Point (dn n) => field z.1 j z.2) =
      fun z => ⟪z.1, featLevel j z.2⟫ := rfl
  rw [h]
  exact contDiff_fst.inner ℝ ((contDiff_featLevel j).comp contDiff_snd)

lemma contDiff_energy_joint (j : Lvl n) (p : Deg n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => energy z.1 j p z.2 := by
  have h : (fun z : Coef n × Point (dn n) => energy z.1 j p z.2) =
      fun z => fieldp z.1 j p z.2 / ((n : ℝ) * aa n j p ^ 2) := rfl
  rw [h]
  exact (contDiff_fieldp_joint j p).div_const _

/-! ## The gate -/

/-- The sum inside the logarithm of the gate (19). -/
noncomputable def coshSum (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) : ℝ :=
  ∑ p : Deg n, 2 * Real.cosh (tau n / (epsG * beta c n i) * (energy Ξ i p x + beta c n i))

lemma coshSum_pos (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 < coshSum c Ξ i x := by
  have hne : Nonempty (Deg n) := ⟨⟨4, four_mem_degs n⟩⟩
  exact Finset.sum_pos (fun p _ => mul_pos two_pos (Real.cosh_pos _)) Finset.univ_nonempty

lemma gate_eq (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gate c Ξ i x =
      (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk x j‖ / Real.sqrt n)) *
        gCut ((1 / tau n) * Real.log (coshSum c Ξ i x)) := rfl

lemma gate_nonneg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 ≤ gate c Ξ i x := by
  rw [gate_eq]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Jcut_nonneg _) (gCut_nonneg _)

lemma gateProd_nonneg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 ≤ gateProd c Ξ i x :=
  Finset.prod_nonneg fun _ _ => gate_nonneg c Ξ _ x

lemma contDiff_coshSum_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => coshSum c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => coshSum c z.1 i z.2) = fun z =>
      ∑ p : Deg n, 2 * Real.cosh (tau n / (epsG * beta c n i) *
        (energy z.1 i p z.2 + beta c n i)) := rfl
  rw [h]
  exact ContDiff.sum fun p _ => contDiff_const.mul
    ((contDiff_const.mul ((contDiff_energy_joint i p).add contDiff_const)).cosh)

/-- The gate is smooth, jointly in the coefficients and the point. -/
theorem contDiff_gate_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => gate c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => gate c z.1 i z.2) = fun z =>
      (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk z.2 j‖ / Real.sqrt n)) *
        gCut ((1 / tau n) * Real.log (coshSum c z.1 i z.2)) := rfl
  rw [h]
  have hJ : ∀ j : Lvl n, ContDiff ℝ ∞ fun z : Coef n × Point (dn n) =>
      Jcut (‖blk z.2 j‖ / Real.sqrt n) := fun j =>
    (contDiff_radial contDiff_Jcut (r0 := 0.725) (by norm_num)
      (fun r hr => Jcut_of_le hr) j).comp contDiff_snd
  have hlog : ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => Real.log (coshSum c z.1 i z.2) :=
    (contDiff_coshSum_joint c i).log fun z => (coshSum_pos c z.1 i z.2).ne'
  exact (contDiff_prod fun j _ => hJ j).mul (contDiff_gCut.comp (contDiff_const.mul hlog))

/-- The gate product is smooth, jointly in the coefficients and the point. -/
theorem contDiff_gateProd_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => gateProd c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => gateProd c z.1 i z.2) = fun z =>
      ∏ j ∈ Finset.univ.filter (fun j : Lvl n => j < i), gate c z.1 j z.2 := rfl
  rw [h]
  exact contDiff_prod fun j _ => contDiff_gate_joint c j

/-- The prefix potentials are smooth, jointly in the coefficients and the point. -/
theorem contDiff_Vpre_joint (c : Consts) (k : ℕ) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => Vpre c z.1 k z.2 := by
  have h : (fun z : Coef n × Point (dn n) => Vpre c z.1 k z.2) = fun z =>
      3 / 4 * ‖z.2‖ ^ 2 + ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < k),
        gateProd c z.1 j z.2 * Ucut c n j (field z.1 j z.2) := rfl
  rw [h]
  have hB : ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => ‖z.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  exact (contDiff_const.mul hB).add (ContDiff.sum fun j _ =>
    (contDiff_gateProd_joint c j).mul ((contDiff_Ucut c n j).comp (contDiff_field_joint j)))

/-! ## Smoothness in the point -/

theorem contDiff_gate (c : Consts) (Ξ : Coef n) (i : Lvl n) : ContDiff ℝ ∞ (gate c Ξ i) := by
  have h := (contDiff_gate_joint c i).comp (contDiff_prodMk_right Ξ)
  exact h

theorem contDiff_gateProd (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    ContDiff ℝ ∞ (gateProd c Ξ i) := by
  have h := (contDiff_gateProd_joint c i).comp (contDiff_prodMk_right Ξ)
  exact h

/-- **Lemma 4.1.** The prefix potentials are smooth. -/
theorem contDiff_Vpre (c : Consts) (Ξ : Coef n) (k : ℕ) : ContDiff ℝ ∞ (Vpre c Ξ k) := by
  have h := (contDiff_Vpre_joint c k).comp (contDiff_prodMk_right Ξ)
  exact h

lemma differentiable_gateProd (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    Differentiable ℝ (gateProd c Ξ i) :=
  (contDiff_gateProd c Ξ i).differentiable (by simp)

lemma differentiable_Vpre (c : Consts) (Ξ : Coef n) (k : ℕ) : Differentiable ℝ (Vpre c Ξ k) :=
  (contDiff_Vpre c Ξ k).differentiable (by simp)

/-! ## Measurability of the gradients -/

/-- The gradient in the point of a jointly continuous function is a Borel function of the
parameter and the point. -/
lemma measurable_gradient_param {f : Coef n → Point (dn n) → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Measurable fun z : Coef n × Point (dn n) => gradient (f z.1) z.2 := by
  have h1 : Measurable fun z : Coef n × Point (dn n) => fderiv ℝ (f z.1) z.2 :=
    measurable_fderiv_with_param ℝ hf
  have h2 : Measurable fun L : Point (dn n) →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ (Point (dn n))).symm L :=
    (InnerProductSpace.toDual ℝ (Point (dn n))).symm.continuous.measurable
  have h3 := h2.comp h1
  exact h3

lemma measurable_gradient_Vpre (c : Consts) (k : ℕ) :
    Measurable fun z : Coef n × Point (dn n) => gradient (Vpre c z.1 k) z.2 :=
  measurable_gradient_param (f := fun Ξ => Vpre c Ξ k) (contDiff_Vpre_joint c k).continuous

lemma measurable_gradient_gateProd (c : Consts) (i : Lvl n) :
    Measurable fun z : Coef n × Point (dn n) => gradient (gateProd c z.1 i) z.2 :=
  measurable_gradient_param (f := fun Ξ => gateProd c Ξ i) (contDiff_gateProd_joint c i).continuous

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Gate.Prefix ====================

section

/-!
# The step from `V_{i-1}` to `V_i`, and the dependence on the coefficients of lower levels

Zhou, Suzuki, arXiv:2611.05813, §4.1 and Lemma 4.5 (p. 32): `V_i = V_{i-1} + A_i U_i(H_i)`, hence
`grad V_i = grad V_{i-1} + U_i(H_i) grad A_i + A_i U_i'(H_i) grad H_i`; the gate product `A_i` is
nonnegative, so its gradient vanishes at its zeros; and `A_i`, `V_{i-1}` depend on the coefficient
vector only through its blocks of levels `< i`.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Dependence on the coefficients -/

lemma fieldp_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (p : Deg n) (x : Point (dn n)) : fieldp Ξ j p x = fieldp Ξ' j p x := by
  unfold fieldp
  rw [inner_eq_sum, inner_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.1 = (j, p)
  · rw [h k (by rw [hk])]
  · have h0 : feat j p x k = 0 := by
      show (if k.1 = (j, p) then _ else _) = _
      rw [if_neg hk]
    rw [h0, mul_zero, mul_zero]

lemma field_eq_sum (Ξ : Coef n) (j : Lvl n) (x : Point (dn n)) :
    field Ξ j x = ∑ p : Deg n, fieldp Ξ j p x := by
  unfold field fieldp featLevel
  rw [inner_sum]

lemma field_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (x : Point (dn n)) : field Ξ j x = field Ξ' j x := by
  rw [field_eq_sum, field_eq_sum]
  exact Finset.sum_congr rfl fun p _ => fieldp_congr h p x

lemma energy_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (p : Deg n) (x : Point (dn n)) : energy Ξ j p x = energy Ξ' j p x := by
  unfold energy
  rw [fieldp_congr h p x]

/-- The gate of level `j` depends only on the coefficients of level `j`. -/
lemma gate_congr (c : Consts) {Ξ Ξ' : Coef n} {j : Lvl n}
    (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k) : gate c Ξ j = gate c Ξ' j := by
  funext x
  rw [gate_eq, gate_eq]
  have e : coshSum c Ξ j x = coshSum c Ξ' j x := by
    unfold coshSum
    exact Finset.sum_congr rfl fun p _ => by rw [energy_congr h p x]
  rw [e]

/-- `A_i` depends only on the coefficients of levels `< i`. -/
lemma gateProd_congr (c : Consts) {Ξ Ξ' : Coef n} {i : Lvl n}
    (h : ∀ k : CIdx n, k.1.1 < i → Ξ k = Ξ' k) : gateProd c Ξ i = gateProd c Ξ' i := by
  funext x
  unfold gateProd
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j < i := (Finset.mem_filter.1 hj).2
  rw [gate_congr c (fun k hk => h k (by rw [hk]; exact hji))]

/-- `Vpre c Ξ m` depends only on the coefficients of levels `< m`. -/
lemma Vpre_congr (c : Consts) {Ξ Ξ' : Coef n} {m : ℕ}
    (h : ∀ k : CIdx n, (k.1.1 : ℕ) < m → Ξ k = Ξ' k) : Vpre c Ξ m = Vpre c Ξ' m := by
  funext x
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m),
        gateProd c Ξ j x * Ucut c n j (field Ξ j x) =
      ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m),
        gateProd c Ξ' j x * Ucut c n j (field Ξ' j x) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : (j : ℕ) < m := (Finset.mem_filter.1 hj).2
    have hA : gateProd c Ξ j = gateProd c Ξ' j :=
      gateProd_congr (i := j) c fun k hk => h k (lt_trans (Fin.lt_def.1 hk) hjm)
    have hF : field Ξ j x = field Ξ' j x :=
      field_congr (j := j) (fun k hk => h k (by rw [hk]; exact hjm)) x
    rw [hA, hF]
  show Bq x + _ = Bq x + _
  rw [hsum]

/-! ## One step of the potential -/

/-- `V_i = V_{i-1} + A_i U_i(H_i)`. -/
lemma Vpre_succ (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    Vpre c Ξ (i + 1) =
      fun x => Vpre c Ξ i x + gateProd c Ξ i x * Ucut c n i (field Ξ i x) := by
  funext x
  unfold Vpre
  have hs : Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ) + 1) =
      insert i (Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (Fin.ext h1)
    · rintro (h1 | h1)
      · rw [h1]
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h1
  have hni : i ∉ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ)) := by
    rw [Finset.mem_filter]
    exact fun h => lt_irrefl _ h.2
  rw [hs, Finset.sum_insert hni]
  ring

lemma inner_gradient {d : ℕ} (f : Point d → ℝ) (x v : Point d) :
    ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

lemma differentiable_Ucut (c : Consts) (n i : ℕ) : Differentiable ℝ (Ucut c n i) :=
  (contDiff_Ucut c n i).differentiable (by simp)

/-- `grad V_i = grad V_{i-1} + U_i(H_i) grad A_i + A_i U_i'(H_i) grad H_i`, at every point. -/
theorem gradient_Vpre_succ (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gradient (Vpre c Ξ (i + 1)) x = gradient (Vpre c Ξ i) x +
      (Ucut c n i (field Ξ i x) • gradient (gateProd c Ξ i) x +
        (gateProd c Ξ i x * deriv (Ucut c n i) (field Ξ i x)) • gradient (field Ξ i) x) := by
  have hV : HasFDerivAt (Vpre c Ξ i) (fderiv ℝ (Vpre c Ξ i) x) x :=
    (differentiable_Vpre c Ξ i x).hasFDerivAt
  have hA : HasFDerivAt (gateProd c Ξ i) (fderiv ℝ (gateProd c Ξ i) x) x :=
    (differentiable_gateProd c Ξ i x).hasFDerivAt
  have hH : HasFDerivAt (field Ξ i) (fderiv ℝ (field Ξ i) x) x :=
    (differentiable_field Ξ i x).hasFDerivAt
  have hU : HasDerivAt (Ucut c n i) (deriv (Ucut c n i) (field Ξ i x)) (field Ξ i x) :=
    (differentiable_Ucut c n i _).hasDerivAt
  have hUH : HasFDerivAt (fun y => Ucut c n i (field Ξ i y))
      (deriv (Ucut c n i) (field Ξ i x) • fderiv ℝ (field Ξ i) x) x :=
    hU.comp_hasFDerivAt x hH
  have hsum := hV.add (hA.mul hUH)
  have e : fderiv ℝ (Vpre c Ξ (i + 1)) x = fderiv ℝ (Vpre c Ξ i) x +
      (gateProd c Ξ i x • (deriv (Ucut c n i) (field Ξ i x) • fderiv ℝ (field Ξ i) x) +
        Ucut c n i (field Ξ i x) • fderiv ℝ (gateProd c Ξ i) x) := by
    rw [Vpre_succ]
    exact hsum.fderiv
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient, inner_gradient, inner_gradient, e]
  show fderiv ℝ (Vpre c Ξ i) x v +
    (gateProd c Ξ i x * (deriv (Ucut c n i) (field Ξ i x) * fderiv ℝ (field Ξ i) x v) +
      Ucut c n i (field Ξ i x) * fderiv ℝ (gateProd c Ξ i) x v) = _
  ring

/-- The gradient of the gate product vanishes at its zeros (it is nonnegative). -/
theorem gradient_gateProd_eq_zero (c : Consts) (Ξ : Coef n) (i : Lvl n) {x : Point (dn n)}
    (h : gateProd c Ξ i x = 0) : gradient (gateProd c Ξ i) x = 0 := by
  have hmin : IsLocalMin (gateProd c Ξ i) x := by
    show ∀ᶠ y in nhds x, gateProd c Ξ i x ≤ gateProd c Ξ i y
    refine Filter.Eventually.of_forall fun y => ?_
    rw [h]
    exact gateProd_nonneg c Ξ i y
  unfold gradient
  rw [hmin.fderiv_eq_zero, map_zero]

/-- `H_{i,p}(x) = C_i(x) F_{i,p}(x_i/‖x_i‖, …)`. -/
lemma fieldp_eq_Ccut_mul (Ξ : Coef n) (i : Lvl n) (p : Deg n) (x : Point (dn n)) :
    fieldp Ξ i p x = Ccut i x * angF Ξ i p (dir x) := by
  have hR : Ccut i x * angF Ξ i p (dir x) =
      ∑ ι : Fin (p.1 * S n i) → Fin n, Ξ ⟨(i, p), ι⟩ *
        (Real.sqrt n * aa n i p * Ccut i x * tensorPow i p.1 (dir x) ι) := by
    unfold angF
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ι _ => by ring
  rw [hR]
  unfold fieldp
  rw [inner_eq_sum, Fintype.sum_sigma, Finset.sum_eq_single (i, p)]
  · refine Finset.sum_congr rfl fun ι _ => ?_
    show Ξ ⟨(i, p), ι⟩ * (if (i, p) = (i, p) then
      Real.sqrt n * aa n i p * Ccut i x * tensorPow i p.1 (dir x) ι else 0) = _
    rw [if_pos rfl]
  · intro b _ hb
    refine Finset.sum_eq_zero fun ι _ => ?_
    show Ξ ⟨b, ι⟩ * (if b = (i, p) then
      Real.sqrt n * aa n b.1 b.2 * Ccut b.1 x * tensorPow b.1 b.2.1 (dir x) ι else 0) = 0
    rw [if_neg hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Mass.Reflect ====================

section

/-!
# The expected weight is at most the linear weight (first part of Lemma 6.2)

Zhou, Suzuki, arXiv:2611.05813, §6.2, Fact 10 and the proof of `E Z ≤ M` (pp. 50–51).

For a fixed point `x` the loads `A_i U_i(H_i)` are replaced by the linear loads `β_i H_i` one level
at a time, from the top level down. At level `k` the sign of the coefficients of level `k` is
reversed: this preserves the coefficient law, reverses `H_k`, and leaves the loads of the levels
below `k`, the gate product `A_k` and the fields of the levels above `k` unchanged. Averaging the
two signs turns `e^{-A_k U_k(H_k)}` into `cosh(A_k U_k(H_k)) ≤ cosh(β_k H_k)`, since `U_k` is odd
and `|U_k(y)| ≤ β_k |y|`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Mass

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate OAI.LogConcaveSampling

/-! ## The truncation -/

lemma phiTrunc_eq (t : ℝ) : phiTrunc t = ∫ s in (0 : ℝ)..t, phiD s := rfl

lemma phiD_neg (s : ℝ) : phiD (-s) = phiD s := by
  unfold phiD
  rw [abs_neg]

lemma phiD_nonneg' (s : ℝ) : 0 ≤ phiD s := G2_nonneg _ _

lemma phiD_le_one' (s : ℝ) : phiD s ≤ 1 := G2_le_one _ _

/-- `phi` is odd. -/
lemma phiTrunc_neg (t : ℝ) : phiTrunc (-t) = -phiTrunc t := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) phiD
  simp only [phiD_neg, neg_zero] at h
  rw [phiTrunc_eq, phiTrunc_eq, intervalIntegral.integral_symm, h]

/-- `|phi(t)| ≤ |t|`. -/
lemma abs_phiTrunc_le_abs (t : ℝ) : |phiTrunc t| ≤ |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := 1)
    (f := phiD) (fun s _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (phiD_nonneg' s)]
      exact phiD_le_one' s)
  rw [Real.norm_eq_abs, one_mul, sub_zero] at h
  exact h

/-- `phi(t) = t` for `|t| ≤ 1`. -/
lemma phiTrunc_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : phiTrunc t = t := by
  have h0 : Set.EqOn phiD (fun _ => (1 : ℝ)) (Set.uIcc 0 t) := by
    intro s hs
    have hs1 : |s| ≤ 1 := by
      rcases Set.mem_uIcc.1 hs with h | h
      · rw [abs_of_nonneg h.1]
        exact h.2.trans ((le_abs_self t).trans ht)
      · rw [abs_of_nonpos h.2]
        have := neg_abs_le t
        linarith [h.1]
    show phiD s = 1
    unfold phiD
    exact G2_eq_one (by linarith) (by linarith)
  rw [phiTrunc_eq, intervalIntegral.integral_congr h0, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one]

variable {n : ℕ}

/-- `U_i` is odd. -/
lemma Ucut_neg (c : Consts) (i : ℕ) (s : ℝ) : Ucut c n i (-s) = -Ucut c n i s := by
  unfold Ucut
  rw [mul_neg, neg_div, phiTrunc_neg, mul_neg]

/-- `|U_i(s)| ≤ β_i |s|`. -/
lemma abs_Ucut_le (c : Consts) (hn : 0 < n) {i : ℕ} (hβ : 0 < beta c n i) (hlam : 0 < lamN c n)
    (s : ℝ) : |Ucut c n i s| ≤ beta c n i * |s| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnb : 0 < (n : ℝ) * beta c n i := mul_pos hn0 hβ
  have hA : 0 < (n : ℝ) * beta c n i ^ 2 / lamN c n := by positivity
  unfold Ucut
  rw [abs_mul, abs_of_pos hA]
  have h1 := abs_phiTrunc_le_abs (lamN c n * s / ((n : ℝ) * beta c n i))
  have h2 : |lamN c n * s / ((n : ℝ) * beta c n i)| = lamN c n * |s| / ((n : ℝ) * beta c n i) := by
    rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos hnb]
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hA.le
  have h4 : (n : ℝ) * beta c n i ^ 2 / lamN c n * (lamN c n * |s| / ((n : ℝ) * beta c n i)) =
      beta c n i * |s| := by
    field_simp
  linarith

/-- `U_i(s) = β_i s` where the truncation is inactive. -/
lemma Ucut_eq_of_abs_le (c : Consts) (hn : 0 < n) {i : ℕ} (hβ : 0 < beta c n i)
    (hlam : 0 < lamN c n) {s : ℝ} (hs : lamN c n * |s| ≤ (n : ℝ) * beta c n i) :
    Ucut c n i s = beta c n i * s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnb : 0 < (n : ℝ) * beta c n i := mul_pos hn0 hβ
  have h1 : |lamN c n * s / ((n : ℝ) * beta c n i)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos hnb]
    exact div_le_one_of_le₀ hs hnb.le
  unfold Ucut
  rw [phiTrunc_of_abs_le h1]
  field_simp

/-! ## Gates are at most one -/

lemma gate_le_one (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) : gate c Ξ i x ≤ 1 := by
  rw [gate_eq]
  have h1 : (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk x j‖ / Real.sqrt n)) ≤
      1 := Finset.prod_le_one (fun _ _ => Jcut_nonneg _) fun _ _ => Jcut_le_one _
  exact mul_le_one₀ h1 (gCut_nonneg _) (gCut_le_one _)

lemma gateProd_le_one (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gateProd c Ξ i x ≤ 1 :=
  Finset.prod_le_one (fun _ _ => gate_nonneg c Ξ _ x) fun _ _ => gate_le_one c Ξ _ x

/-! ## Reversing the sign of one level -/

/-- The linear isometry reversing the sign of the coefficients of level `k`. -/
noncomputable def lvlRefl (k : Lvl n) : Coef n ≃ₗᵢ[ℝ] Coef n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun κ : CIdx n =>
    if κ.1.1 = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma lvlRefl_of_ne (k : Lvl n) (Ξ : Coef n) {κ : CIdx n} (h : κ.1.1 ≠ k) :
    lvlRefl k Ξ κ = Ξ κ := by
  simp [lvlRefl, h]

lemma lvlRefl_of_eq (k : Lvl n) (Ξ : Coef n) {κ : CIdx n} (h : κ.1.1 = k) :
    lvlRefl k Ξ κ = (-Ξ) κ := by
  simp [lvlRefl, h]

lemma field_lvlRefl_ne (k : Lvl n) (Ξ : Coef n) {i : Lvl n} (h : i ≠ k) (x : Point (dn n)) :
    field (lvlRefl k Ξ) i x = field Ξ i x :=
  field_congr (fun κ hκ => lvlRefl_of_ne k Ξ (by rw [hκ]; exact h)) x

lemma field_lvlRefl_self (k : Lvl n) (Ξ : Coef n) (x : Point (dn n)) :
    field (lvlRefl k Ξ) k x = -field Ξ k x := by
  have h1 : field (lvlRefl k Ξ) k x = field (-Ξ) k x :=
    field_congr (fun κ hκ => lvlRefl_of_eq k Ξ hκ) x
  rw [h1]
  unfold field
  rw [inner_neg_left]

lemma gateProd_lvlRefl (c : Consts) (k : Lvl n) (Ξ : Coef n) {i : Lvl n} (h : i ≤ k)
    (x : Point (dn n)) : gateProd c (lvlRefl k Ξ) i x = gateProd c Ξ i x := by
  have h1 : gateProd c (lvlRefl k Ξ) i = gateProd c Ξ i :=
    gateProd_congr c fun κ hκ => lvlRefl_of_ne k Ξ (ne_of_lt (lt_of_lt_of_le hκ h))
  rw [h1]

/-! ## The interpolation between the truncated and the linear loads -/

/-- The load of level `i` when the levels `< k` carry the gated truncated load and the levels
`≥ k` the linear load. -/
noncomputable def loadK (c : Consts) (Ξ : Coef n) (x : Point (dn n)) (k : ℕ) (i : Lvl n) : ℝ :=
  if (i : ℕ) < k then gateProd c Ξ i x * Ucut c n i (field Ξ i x) else beta c n i * field Ξ i x

/-- The expectation of the weight with the loads `loadK`. -/
noncomputable def IK (c : Consts) (x : Point (dn n)) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ Ξ, ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c Ξ x k i)) ∂mu n

lemma continuous_gateProd_left (c : Consts) (i : Lvl n) (x : Point (dn n)) :
    Continuous fun Ξ : Coef n => gateProd c Ξ i x := by
  have h := (contDiff_gateProd_joint c i).continuous.comp
    (Continuous.prodMk_left (X := Coef n) x)
  exact h

lemma continuous_field_left (i : Lvl n) (x : Point (dn n)) :
    Continuous fun Ξ : Coef n => field Ξ i x := by
  have h := (contDiff_field_joint (n := n) i).continuous.comp
    (Continuous.prodMk_left (X := Coef n) x)
  exact h

lemma continuous_loadK (c : Consts) (x : Point (dn n)) (k : ℕ) (i : Lvl n) :
    Continuous fun Ξ : Coef n => loadK c Ξ x k i := by
  unfold loadK
  by_cases h : (i : ℕ) < k
  · simp only [if_pos h]
    exact (continuous_gateProd_left c i x).mul
      ((contDiff_Ucut c n i).continuous.comp (continuous_field_left i x))
  · simp only [if_neg h]
    exact continuous_const.mul (continuous_field_left i x)

lemma measurable_weightK (c : Consts) (x : Point (dn n)) (k : ℕ) :
    Measurable fun Ξ : Coef n => ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c Ξ x k i)) := by
  have h : Continuous fun Ξ : Coef n => ∑ i : Lvl n, loadK c Ξ x k i :=
    continuous_finset_sum _ fun i _ => continuous_loadK c x k i
  exact (Real.continuous_exp.comp h.neg).measurable.ennreal_ofReal

lemma loadK_lvlRefl_ne (c : Consts) (k : Lvl n) (Ξ : Coef n) (x : Point (dn n)) (m : ℕ)
    (hm : m ≤ (k : ℕ) + 1) {i : Lvl n} (hi : i ≠ k) :
    loadK c (lvlRefl k Ξ) x m i = loadK c Ξ x m i := by
  unfold loadK
  rw [field_lvlRefl_ne k Ξ hi]
  by_cases h : (i : ℕ) < m
  · have hik : i ≤ k := by
      have : (i : ℕ) ≤ (k : ℕ) := by omega
      exact this
    rw [if_pos h, if_pos h, gateProd_lvlRefl c k Ξ hik]
  · rw [if_neg h, if_neg h]

lemma loadK_succ_ne (c : Consts) (k : Lvl n) (Ξ : Coef n) (x : Point (dn n)) {i : Lvl n}
    (hi : i ≠ k) : loadK c Ξ x ((k : ℕ) + 1) i = loadK c Ξ x k i := by
  have hne : (i : ℕ) ≠ (k : ℕ) := fun h => hi (Fin.ext h)
  unfold loadK
  by_cases h : (i : ℕ) < k
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-- **One level.** Replacing the gated truncated load of level `k` by the linear load does not
decrease the expected weight. -/
theorem IK_succ_le (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i) (hlam : 0 < lamN c n)
    (x : Point (dn n)) (k : Lvl n) : IK c x ((k : ℕ) + 1) ≤ IK c x k := by
  obtain ⟨R, hR⟩ : ∃ R : Coef n ≃ₗᵢ[ℝ] Coef n, R = lvlRefl k := ⟨_, rfl⟩
  -- the loads of the other levels
  obtain ⟨S, hS⟩ : ∃ S : Coef n → ℝ,
      S = fun Ξ => ∑ i ∈ Finset.univ.erase k, loadK c Ξ x k i := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Coef n → ℝ, a = fun Ξ => gateProd c Ξ k x := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Coef n → ℝ, H = fun Ξ => field Ξ k x := ⟨_, rfl⟩
  obtain ⟨β, hβk⟩ : ∃ β : ℝ, β = beta c n k := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ, U = Ucut c n k := ⟨_, rfl⟩
  have hsplit : ∀ (m : ℕ) (Ξ : Coef n),
      ∑ i : Lvl n, loadK c Ξ x m i = loadK c Ξ x m k + ∑ i ∈ Finset.univ.erase k, loadK c Ξ x m i :=
    fun m Ξ => (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  have hk1 : ∀ Ξ, loadK c Ξ x ((k : ℕ) + 1) k = a Ξ * U (H Ξ) := fun Ξ => by
    rw [ha, hH, hU]
    unfold loadK
    rw [if_pos (Nat.lt_succ_self _)]
  have hk0 : ∀ Ξ, loadK c Ξ x k k = β * H Ξ := fun Ξ => by
    rw [hH, hβk]
    unfold loadK
    rw [if_neg (lt_irrefl _)]
  have hS1 : ∀ Ξ, ∑ i ∈ Finset.univ.erase k, loadK c Ξ x ((k : ℕ) + 1) i = S Ξ := fun Ξ => by
    rw [hS]
    exact Finset.sum_congr rfl fun i hi => loadK_succ_ne c k Ξ x (Finset.ne_of_mem_erase hi)
  have hSR : ∀ Ξ, S (R Ξ) = S Ξ := fun Ξ => by
    rw [hS, hR]
    exact Finset.sum_congr rfl fun i hi =>
      loadK_lvlRefl_ne c k Ξ x k (Nat.le_succ _) (Finset.ne_of_mem_erase hi)
  have haR : ∀ Ξ, a (R Ξ) = a Ξ := fun Ξ => by
    rw [ha, hR]
    exact gateProd_lvlRefl c k Ξ le_rfl x
  have hHR : ∀ Ξ, H (R Ξ) = -H Ξ := fun Ξ => by
    rw [hH, hR]
    exact field_lvlRefl_self k Ξ x
  have hUodd : ∀ s, U (-s) = -U s := fun s => by
    rw [hU]
    exact Ucut_neg c k s
  -- the four exponents
  have e1 : ∀ Ξ, ∑ i : Lvl n, loadK c Ξ x ((k : ℕ) + 1) i = a Ξ * U (H Ξ) + S Ξ := fun Ξ => by
    rw [hsplit, hk1, hS1]
  have e2 : ∀ Ξ, ∑ i : Lvl n, loadK c (R Ξ) x ((k : ℕ) + 1) i = -(a Ξ * U (H Ξ)) + S Ξ :=
    fun Ξ => by
      rw [e1, haR, hHR, hUodd, hSR, mul_neg]
  have e3 : ∀ Ξ, ∑ i : Lvl n, loadK c Ξ x k i = β * H Ξ + S Ξ := fun Ξ => by
    rw [hsplit, hk0, hS]
  have e4 : ∀ Ξ, ∑ i : Lvl n, loadK c (R Ξ) x k i = -(β * H Ξ) + S Ξ := fun Ξ => by
    rw [e3, hHR, hSR, mul_neg]
  -- pointwise comparison
  have hpt : ∀ Ξ,
      ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c Ξ x ((k : ℕ) + 1) i)) +
        ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c (R Ξ) x ((k : ℕ) + 1) i)) ≤
      ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c Ξ x k i)) +
        ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c (R Ξ) x k i)) := by
    intro Ξ
    rw [e1, e2, e3, e4, ← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
      ← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ha0 : 0 ≤ a Ξ := by
      rw [ha]
      exact gateProd_nonneg c Ξ k x
    have ha1 : a Ξ ≤ 1 := by
      rw [ha]
      exact gateProd_le_one c Ξ k x
    have hUle : |U (H Ξ)| ≤ β * |H Ξ| := by
      rw [hU, hβk]
      exact abs_Ucut_le c hn (hβ k) hlam _
    have hβ0 : 0 < β := by
      rw [hβk]
      exact hβ k
    have habs : |a Ξ * U (H Ξ)| ≤ |β * H Ξ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_pos hβ0]
      calc a Ξ * |U (H Ξ)| ≤ 1 * |U (H Ξ)| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
        _ = |U (H Ξ)| := one_mul _
        _ ≤ β * |H Ξ| := hUle
    have hcosh := Real.cosh_le_cosh.2 habs
    rw [Real.cosh_eq, Real.cosh_eq] at hcosh
    have hs : 0 < Real.exp (-S Ξ) := Real.exp_pos _
    have hx1 : Real.exp (-(a Ξ * U (H Ξ) + S Ξ)) =
        Real.exp (-(a Ξ * U (H Ξ))) * Real.exp (-S Ξ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hx2 : Real.exp (-(-(a Ξ * U (H Ξ)) + S Ξ)) =
        Real.exp (a Ξ * U (H Ξ)) * Real.exp (-S Ξ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hx3 : Real.exp (-(β * H Ξ + S Ξ)) = Real.exp (-(β * H Ξ)) * Real.exp (-S Ξ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hx4 : Real.exp (-(-(β * H Ξ) + S Ξ)) = Real.exp (β * H Ξ) * Real.exp (-S Ξ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hx1, hx2, hx3, hx4, ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hs.le
    linarith
  -- integrate
  have hinv : ∀ m : ℕ, ∫⁻ Ξ, ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c (R Ξ) x m i)) ∂mu n =
      IK c x m := fun m =>
    lintegral_comp_isometry (E := Coef n) R
      (fun Ξ => ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c Ξ x m i)))
  have h2 : IK c x ((k : ℕ) + 1) + IK c x ((k : ℕ) + 1) ≤ IK c x k + IK c x k := by
    have hl : IK c x ((k : ℕ) + 1) + IK c x ((k : ℕ) + 1) =
        ∫⁻ Ξ, (ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c Ξ x ((k : ℕ) + 1) i)) +
          ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c (R Ξ) x ((k : ℕ) + 1) i))) ∂mu n := by
      rw [lintegral_add_left (measurable_weightK c x _), hinv]
      rfl
    have hr : IK c x k + IK c x k =
        ∫⁻ Ξ, (ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c Ξ x k i)) +
          ENNReal.ofReal (Real.exp (-∑ i : Lvl n, loadK c (R Ξ) x k i))) ∂mu n := by
      rw [lintegral_add_left (measurable_weightK c x _), hinv]
      rfl
    rw [hl, hr]
    exact lintegral_mono hpt
  rw [← two_mul, ← two_mul] at h2
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

lemma IK_le_zero (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i) (hlam : 0 < lamN c n)
    (x : Point (dn n)) : ∀ k : ℕ, k ≤ hh n + 1 → IK c x k ≤ IK c x 0
  | 0, _ => le_rfl
  | k + 1, hk =>
      (IK_succ_le c hn hβ hlam x ⟨k, by omega⟩).trans (IK_le_zero c hn hβ hlam x k (by omega))

/-- **`E_Ξ w(Ξ, x) ≤ m(x)`** for every `x`. -/
theorem lintegral_wt_le_mtilt (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i)
    (hlam : 0 < lamN c n) (x : Point (dn n)) :
    ∫⁻ Ξ, ENNReal.ofReal (wt c Ξ x) ∂mu n ≤ mtilt c n x := by
  have h := IK_le_zero c hn hβ hlam x (hh n + 1) le_rfl
  have hl : IK c x (hh n + 1) = ∫⁻ Ξ, ENNReal.ofReal (wt c Ξ x) ∂mu n := by
    unfold IK wt
    refine lintegral_congr fun Ξ => ?_
    have : ∀ i : Lvl n, loadK c Ξ x (hh n + 1) i =
        gateProd c Ξ i x * Ucut c n i (field Ξ i x) := fun i => by
      unfold loadK
      rw [if_pos i.2]
    simp only [this]
  have hr : IK c x 0 = mtilt c n x := by
    unfold IK mtilt
    refine lintegral_congr fun Ξ => ?_
    have : ∀ i : Lvl n, loadK c Ξ x 0 i = beta c n i * field Ξ i x := fun i => by
      unfold loadK
      rw [if_neg (Nat.not_lt_zero _)]
    simp only [this]
  rw [hl, hr] at h
  exact h

end SampQueryLB.Dev.Mass

end

-- ==================== P2M.SampQueryLB.Gauss.Tails ====================

section

/-!
# One-dimensional Gaussian tails and an exponential moment

Used for the two error terms of Theorem 6 of Zhou, Suzuki, arXiv:2611.05813 (p. 38): the
unobserved part is a centred Gaussian variable (Corollary 3.6), and the seen part is a sum of
squares of standard Gaussian innovations (Lemma 3.7).

* `gaussianReal_abs_ge_le`: `P(|x| ≥ s) ≤ 2 e^{−s²/(2v)}` under `N(0, v)`;
* `lintegral_exp_sq_div_gaussianReal`: `∫ e^{(x−μ)²/(4v)} dN(μ, v) = √2`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

lemma hasSubgaussianMGF_gaussianReal (v : ℝ≥0) :
    HasSubgaussianMGF (fun x : ℝ => x) v (gaussianReal 0 v) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [mgf_gaussianReal (μ := 0) (v := v) (by simp)]
    simp

/-- `P(|x| ≥ s) ≤ 2 e^{−s²/(2v)}` under `N(0, v)`. -/
lemma gaussianReal_abs_ge_le (v : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    gaussianReal 0 v {x : ℝ | s ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * v))) := by
  have h1 := (hasSubgaussianMGF_gaussianReal v).measure_ge_le hs
  have h2 := (hasSubgaussianMGF_gaussianReal v).neg.measure_ge_le hs
  have hsub : {x : ℝ | s ≤ |x|} ⊆ {x : ℝ | s ≤ x} ∪ {x : ℝ | s ≤ (-fun x : ℝ => x) x} := by
    intro x hx
    have hx' : s ≤ |x| := hx
    rcases le_abs.1 hx' with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc gaussianReal 0 v {x : ℝ | s ≤ |x|}
      ≤ gaussianReal 0 v ({x : ℝ | s ≤ x} ∪ {x : ℝ | s ≤ (-fun x : ℝ => x) x}) :=
        measure_mono hsub
    _ ≤ gaussianReal 0 v {x : ℝ | s ≤ x} + gaussianReal 0 v {x : ℝ | s ≤ (-fun x : ℝ => x) x} :=
        measure_union_le _ _
    _ = ENNReal.ofReal ((gaussianReal 0 v).real {x : ℝ | s ≤ x}) +
          ENNReal.ofReal ((gaussianReal 0 v).real {x : ℝ | s ≤ (-fun x : ℝ => x) x}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * v))) +
          ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * v))) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * v))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

/-- `∫ e^{(x−μ)²/(4v)} dN(μ, v) = √2`. -/
lemma lintegral_exp_sq_div_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((x - μ) ^ 2 / (4 * v))) ∂(gaussianReal μ v) =
      ENNReal.ofReal (Real.sqrt 2) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hb : (0 : ℝ) < 1 / (4 * v) := by positivity
  rw [lintegral_gaussianReal_eq μ hv]
  have h1 : ∀ x : ℝ, gaussianPDF μ v x * ENNReal.ofReal (Real.exp ((x - μ) ^ 2 / (4 * v))) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(1 / (4 * v)) * (x - μ) ^ 2)) := by
    intro x
    show ENNReal.ofReal (gaussianPDFReal μ v x) * _ = _
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
    congr 1
    simp only
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h1]
  have hint : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(1 / (4 * v)) * (x - μ) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb).comp_sub_right μ).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => by positivity)]
  congr 1
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / (4 * v)) * x ^ 2)) μ,
    integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  have hpi := Real.pi_pos
  field_simp
  ring

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Linear ====================

section

/-!
# Linear functionals of a standard Gaussian

For `G ∼ N(0, I_E)` and `u ∈ E`, `⟨G, u⟩ ∼ N(0, ‖u‖²)`, with the two-sided tail bound
`P(|⟨G, b⟩| ≥ s) ≤ 2 e^{-s²/(2B²)}` for `‖b‖ ≤ B`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

section Tail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma map_inner_std (u : E) :
    (stdGaussian E).map (fun G : E => ⟪G, u⟫) = gaussianReal 0 (Real.toNNReal (‖u‖ ^ 2)) := by
  have hfun : (fun G : E => ⟪G, u⟫) = ⇑(innerSL ℝ u) := by
    funext G
    rw [innerSL_apply_apply, real_inner_comm]
  have hgl : HasGaussianLaw (⇑(innerSL ℝ u)) (stdGaussian E) := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (innerSL ℝ u)
    simpa using h
  rw [hfun, hgl.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm]

/-- `P(|⟨G, b⟩| ≥ s) ≤ 2 e^{-s²/(2B²)}` for `‖b‖ ≤ B`. -/
lemma std_abs_inner_ge_le (b : E) {B s : ℝ} (hb : ‖b‖ ≤ B) (hs : 0 < s) :
    stdGaussian E {G : E | s ≤ |⟪G, b⟫|} ≤
      ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * B ^ 2))) := by
  have hset : {G : E | s ≤ |⟪G, b⟫|} = (fun G : E => ⟪G, b⟫) ⁻¹' {x : ℝ | s ≤ |x|} := rfl
  have hmeas : MeasurableSet {x : ℝ | s ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hm : Measurable fun G : E => ⟪G, b⟫ := measurable_id.inner measurable_const
  rw [hset, ← Measure.map_apply hm hmeas, map_inner_std]
  by_cases hu0 : ‖b‖ = 0
  · rw [hu0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      gaussianReal_zero_var]
    have hnot : (0 : ℝ) ∉ {x : ℝ | s ≤ |x|} := by
      show ¬ s ≤ |(0 : ℝ)|
      rw [abs_zero]
      exact not_le.2 hs
    have h0 : (Measure.dirac (0 : ℝ)) {x : ℝ | s ≤ |x|} = 0 := by
      rw [Measure.dirac_apply' _ hmeas]
      exact Set.indicator_of_notMem hnot _
    rw [h0]
    exact bot_le
  · have hupos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hu0)
    have hv : ((Real.toNNReal (‖b‖ ^ 2) : ℝ≥0) : ℝ) = ‖b‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
    refine (gaussianReal_abs_ge_le _ hs.le).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hv]
    have h1 : ‖b‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg b) hb 2
    have h2 : s ^ 2 / (2 * B ^ 2) ≤ s ^ 2 / (2 * ‖b‖ ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (by linarith)
    have h3 : -s ^ 2 / (2 * ‖b‖ ^ 2) ≤ -s ^ 2 / (2 * B ^ 2) := by
      rw [neg_div, neg_div]
      linarith
    have h4 := Real.exp_le_exp.2 h3
    linarith

end Tail

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Lemma45 ====================

section

/-!
# Lemma 4.5: the gate as an energy certificate, inactive levels, prefix simulation

Zhou, Suzuki, arXiv:2611.05813, Lemma 4.5 (p. 32).

1. If `G_i(x) > 0` then every `J(‖x_j‖/√n)`, `j ≥ i`, is positive, so `‖x_j‖/√n ∈ (0.725, 0.925)`
   and `C_i(x) = 1`; and the argument of `g` is `< 1`, so each `2 cosh(τ z_p) < e^τ`, i.e.
   `|z_p| < 1`, where `z_p` is the normalized energy error.
2. If `|z_p| ≤ 1/4` for every `p`, the sum of the `2 cosh(τ z_p)` is at most `2 P e^{τ/4}`, which
   is at most `e^{τ/2}` because `τ = 8 log(2P)`; so the argument of `g` is `≤ 1/2`.
3. `A_i ≥ 0` is smooth, so its gradient vanishes at its zeros, and
   `grad V_i = grad V_{i-1} + U_i(H_i) grad A_i + A_i U_i'(H_i) grad H_i`.
4. The same formula, read as a function of the reply `(H_i(x), grad H_i(x))`, is the simulation
   map; `A_i`, `V_{i-1}` and their gradients are Borel functions of `(Ξ, x)` which depend on `Ξ`
   only through its blocks of levels `< i`.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate OAI.LogConcaveSampling

/-! ## The log-sum of hyperbolic cosines -/

lemma exp_abs_le_two_cosh (y : ℝ) : Real.exp |y| ≤ 2 * Real.cosh y := by
  rw [← Real.cosh_abs y, Real.cosh_eq]
  have h := Real.exp_pos (-|y|)
  linarith

lemma two_cosh_le_exp {y b : ℝ} (h : |y| ≤ b) : 2 * Real.cosh y ≤ 2 * Real.exp b := by
  have hb : 0 ≤ b := (abs_nonneg y).trans h
  have h1 : Real.cosh y ≤ Real.cosh b := Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hb])
  have h2 : Real.cosh b ≤ Real.exp b := by
    rw [Real.cosh_eq]
    have h3 : Real.exp (-b) ≤ Real.exp b := Real.exp_le_exp.2 (by linarith)
    linarith
  linarith

/-- If `(1/τ) log Σ_p 2 cosh(κ w_p) < 1` then `κ |w_p| < τ` for every `p`. -/
lemma abs_lt_of_logsum_lt {ι : Type*} [Fintype ι] {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (w : ι → ℝ) (h : (1 / τ) * Real.log (∑ p, 2 * Real.cosh (κ * w p)) < 1) (p : ι) :
    κ * |w p| < τ := by
  have hterm : ∀ q, 0 < 2 * Real.cosh (κ * w q) := fun q => mul_pos two_pos (Real.cosh_pos _)
  have hle : 2 * Real.cosh (κ * w p) ≤ ∑ q, 2 * Real.cosh (κ * w q) :=
    Finset.single_le_sum (f := fun q => 2 * Real.cosh (κ * w q)) (fun q _ => (hterm q).le)
      (Finset.mem_univ p)
  have hS : 0 < ∑ q, 2 * Real.cosh (κ * w q) := lt_of_lt_of_le (hterm p) hle
  have h1 : Real.log (∑ q, 2 * Real.cosh (κ * w q)) < τ := by
    rwa [one_div, inv_mul_lt_iff₀ hτ, mul_one] at h
  have h2 := (Real.log_lt_iff_lt_exp hS).1 h1
  have h3 : Real.exp |κ * w p| < Real.exp τ :=
    lt_of_le_of_lt ((exp_abs_le_two_cosh _).trans hle) h2
  have h4 := Real.exp_lt_exp.1 h3
  rwa [abs_mul, abs_of_pos hκ] at h4

/-- If `|κ w_p| ≤ τ/4` for every `p`, with `τ = 8 log(2P)` and at most `P` indices, then
`(1/τ) log Σ_p 2 cosh(κ w_p) ≤ 1/2`. -/
lemma logsum_le_half {ι : Type*} [Fintype ι] {κ P : ℝ} (hP : 1 ≤ P)
    (hcard : (Fintype.card ι : ℝ) ≤ P) (w : ι → ℝ)
    (hw : ∀ p, |κ * w p| ≤ 8 * Real.log (2 * P) / 4) (p0 : ι) :
    (1 / (8 * Real.log (2 * P))) * Real.log (∑ p, 2 * Real.cosh (κ * w p)) ≤ 1 / 2 := by
  have h2P : (1 : ℝ) ≤ 2 * P := by linarith
  have h2P0 : (0 : ℝ) < 2 * P := by linarith
  have hL : 0 < Real.log (2 * P) := Real.log_pos (by linarith)
  have hτ : 0 < 8 * Real.log (2 * P) := by positivity
  have hS : 0 < ∑ p, 2 * Real.cosh (κ * w p) :=
    Finset.sum_pos (fun q _ => mul_pos two_pos (Real.cosh_pos _)) ⟨p0, Finset.mem_univ p0⟩
  have hexp2 : Real.exp (8 * Real.log (2 * P) / 4) = (2 * P) ^ 2 := by
    rw [show 8 * Real.log (2 * P) / 4 = Real.log (2 * P) + Real.log (2 * P) by ring,
      Real.exp_add, Real.exp_log h2P0]
    ring
  have hexp4 : Real.exp (8 * Real.log (2 * P) / 2) = (2 * P) ^ 4 := by
    rw [show 8 * Real.log (2 * P) / 2 =
        Real.log (2 * P) + Real.log (2 * P) + (Real.log (2 * P) + Real.log (2 * P)) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log h2P0]
    ring
  have hsum : ∑ p, 2 * Real.cosh (κ * w p) ≤ ∑ _p : ι, 2 * (2 * P) ^ 2 :=
    Finset.sum_le_sum fun q _ => by
      have h1 := two_cosh_le_exp (hw q)
      rwa [hexp2] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hle : ∑ p, 2 * Real.cosh (κ * w p) ≤ Real.exp (8 * Real.log (2 * P) / 2) := by
    rw [hexp4]
    calc ∑ p, 2 * Real.cosh (κ * w p) ≤ (Fintype.card ι : ℝ) * (2 * (2 * P) ^ 2) := hsum
      _ ≤ P * (2 * (2 * P) ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * P) ^ 3 := by ring
      _ ≤ (2 * P) ^ 4 := pow_le_pow_right₀ h2P (by norm_num)
  have hlog := (Real.log_le_iff_le_exp hS).2 hle
  rw [one_div, inv_mul_le_iff₀ hτ]
  linarith

lemma card_deg_le_PP (n : ℕ) : Fintype.card (Deg n) ≤ PP n := by
  rw [Fintype.card_coe]
  have hsub : degs n ⊆ Finset.Icc 1 (PP n) := by
    intro p hp
    unfold degs at hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

variable {n : ℕ}

/-! ## Items 1 and 2: the gate and the energies -/

/-- **Lemma 4.5 (1), energy certificate.** -/
theorem gate_pos_imp (c : Consts) {i : Lvl n} (hβ : 0 < beta c n i) {Ξ : Coef n}
    {x : Point (dn n)} (h : 0 < gate c Ξ i x) :
    Ccut i x = 1 ∧ ∀ p : Deg n, |energy Ξ i p x + beta c n i| < epsG * beta c n i := by
  rw [gate_eq] at h
  have hJ : (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j),
      Jcut (‖blk x j‖ / Real.sqrt n)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact lt_irrefl _ h
  have hg : gCut ((1 / tau n) * Real.log (coshSum c Ξ i x)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  constructor
  · unfold Ccut
    refine Finset.prod_eq_one fun j hj => ?_
    have hj0 : Jcut (‖blk x j‖ / Real.sqrt n) ≠ 0 := fun h0 => hJ (Finset.prod_eq_zero hj h0)
    obtain ⟨h1, h2⟩ := Jcut_ne_zero_imp hj0
    exact chiCut_eq_one (by linarith) (by linarith)
  · intro p
    have hε : (0 : ℝ) < epsG := by unfold epsG; norm_num
    have hεβ : 0 < epsG * beta c n i := mul_pos hε hβ
    have hκ : 0 < tau n / (epsG * beta c n i) := div_pos (tau_pos n) hεβ
    have h1 : tau n / (epsG * beta c n i) * |energy Ξ i p x + beta c n i| < tau n :=
      abs_lt_of_logsum_lt (tau_pos n) hκ (fun p : Deg n => energy Ξ i p x + beta c n i)
        (lt_one_of_gCut_ne_zero hg) p
    rw [div_mul_eq_mul_div, div_lt_iff₀ hεβ] at h1
    exact lt_of_mul_lt_mul_left h1 (tau_pos n).le

/-- **Lemma 4.5 (2), gate activation.** -/
theorem gate_eq_one_of (c : Consts) {i : Lvl n} (hβ : 0 < beta c n i) {Ξ : Coef n}
    {x : Point (dn n)} (hJ : ∀ j : Lvl n, i ≤ j → Jcut (‖blk x j‖ / Real.sqrt n) = 1)
    (he : ∀ p : Deg n, |energy Ξ i p x + beta c n i| ≤ 1 / 4 * epsG * beta c n i) :
    gate c Ξ i x = 1 := by
  rw [gate_eq, Finset.prod_eq_one fun j hj => hJ j (Finset.mem_filter.1 hj).2, one_mul]
  refine gCut_eq_one ?_
  have hε : (0 : ℝ) < epsG := by unfold epsG; norm_num
  have hεβ : 0 < epsG * beta c n i := mul_pos hε hβ
  have hκ : 0 < tau n / (epsG * beta c n i) := div_pos (tau_pos n) hεβ
  have hw : ∀ p : Deg n, |tau n / (epsG * beta c n i) * (energy Ξ i p x + beta c n i)| ≤
      8 * Real.log (2 * (PP n : ℝ)) / 4 := by
    intro p
    rw [abs_mul, abs_of_pos hκ]
    have h1 : tau n / (epsG * beta c n i) * (1 / 4 * epsG * beta c n i) =
        8 * Real.log (2 * (PP n : ℝ)) / 4 := by
      rw [div_mul_eq_mul_div, div_eq_iff hεβ.ne']
      unfold tau
      ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (he p) hκ.le
  have hcard : (Fintype.card (Deg n) : ℝ) ≤ (PP n : ℝ) := by exact_mod_cast card_deg_le_PP n
  exact logsum_le_half (κ := tau n / (epsG * beta c n i)) (one_le_PP n) hcard
    (fun p : Deg n => energy Ξ i p x + beta c n i) hw ⟨4, four_mem_degs n⟩

/-! ## Item 3: inactive levels -/

/-- **Lemma 4.5 (3), inactive level.** -/
theorem inactive_level (c : Consts) (Ξ : Coef n) (i : Lvl n) {x : Point (dn n)}
    (h : gateProd c Ξ i x = 0) :
    gradient (gateProd c Ξ i) x = 0 ∧ Vpre c Ξ (i + 1) x = Vpre c Ξ i x ∧
      gradient (Vpre c Ξ (i + 1)) x = gradient (Vpre c Ξ i) x := by
  have hg := gradient_gateProd_eq_zero c Ξ i h
  refine ⟨hg, ?_, ?_⟩
  · rw [Vpre_succ]
    show Vpre c Ξ i x + gateProd c Ξ i x * Ucut c n i (field Ξ i x) = Vpre c Ξ i x
    rw [h, zero_mul, add_zero]
  · rw [gradient_Vpre_succ, hg, h, smul_zero, zero_mul, zero_smul, add_zero, add_zero]

/-! ## Item 4: prefix simulation -/

/-- The simulation map: from the reply `(s, g)` of the field of level `i` at `x`, the value and the
gradient of `V_i` at `x`. -/
noncomputable def simMap (c : Consts) (i : Lvl n)
    (z : Coef n × Point (dn n) × (ℝ × Point (dn n))) : ℝ × Point (dn n) :=
  (Vpre c z.1 i z.2.1 + gateProd c z.1 i z.2.1 * Ucut c n i z.2.2.1,
    gradient (Vpre c z.1 i) z.2.1 + (Ucut c n i z.2.2.1 • gradient (gateProd c z.1 i) z.2.1 +
      (gateProd c z.1 i z.2.1 * deriv (Ucut c n i) z.2.2.1) • z.2.2.2))

lemma measurable_simMap (c : Consts) (i : Lvl n) : Measurable (simMap c i) := by
  have hz : Measurable fun z : Coef n × Point (dn n) × (ℝ × Point (dn n)) => (z.1, z.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hs : Measurable fun z : Coef n × Point (dn n) × (ℝ × Point (dn n)) => z.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hg : Measurable fun z : Coef n × Point (dn n) × (ℝ × Point (dn n)) => z.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hV := (contDiff_Vpre_joint (n := n) c (i : ℕ)).continuous.measurable.comp hz
  have hA := (contDiff_gateProd_joint c i).continuous.measurable.comp hz
  have hU := (contDiff_Ucut c n i).continuous.measurable.comp hs
  have hU' := (measurable_deriv (Ucut c n i)).comp hs
  have hgV := (measurable_gradient_Vpre (n := n) c (i : ℕ)).comp hz
  have hgA := (measurable_gradient_gateProd c i).comp hz
  have h := (hV.add (hA.mul hU)).prodMk (hgV.add ((hU.smul hgA).add ((hA.mul hU').smul hg)))
  exact h

lemma simMap_congr (c : Consts) {i : Lvl n} {Ξ Ξ' : Coef n}
    (h : ∀ k : CIdx n, k.1.1 < i → Ξ k = Ξ' k) (x : Point (dn n)) (r : ℝ × Point (dn n)) :
    simMap c i (Ξ, x, r) = simMap c i (Ξ', x, r) := by
  have hV : Vpre c Ξ i = Vpre c Ξ' i := Vpre_congr c fun k hk => h k (Fin.lt_def.2 hk)
  have hA : gateProd c Ξ i = gateProd c Ξ' i := gateProd_congr c h
  show (Vpre c Ξ i x + gateProd c Ξ i x * Ucut c n i r.1,
      gradient (Vpre c Ξ i) x + (Ucut c n i r.1 • gradient (gateProd c Ξ i) x +
        (gateProd c Ξ i x * deriv (Ucut c n i) r.1) • r.2)) =
    (Vpre c Ξ' i x + gateProd c Ξ' i x * Ucut c n i r.1,
      gradient (Vpre c Ξ' i) x + (Ucut c n i r.1 • gradient (gateProd c Ξ' i) x +
        (gateProd c Ξ' i x * deriv (Ucut c n i) r.1) • r.2))
  rw [hV, hA]

/-- On the reply of the field of level `i`, the simulation map returns the value and the gradient
of `V_i` (at every point). -/
lemma simMap_eq (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    simMap c i (Ξ, x, (field Ξ i x, gradient (field Ξ i) x)) =
      (Vpre c Ξ (i + 1) x, gradient (Vpre c Ξ (i + 1)) x) := by
  refine Prod.ext ?_ ?_
  · show Vpre c Ξ i x + gateProd c Ξ i x * Ucut c n i (field Ξ i x) = Vpre c Ξ (i + 1) x
    rw [Vpre_succ]
  · exact (gradient_Vpre_succ c Ξ i x).symm

/-- The value and the gradient of `V_{i-1}`, as a function of `(Ξ, x)`. -/
noncomputable def simZero (c : Consts) (i : Lvl n) (z : Coef n × Point (dn n)) :
    ℝ × Point (dn n) :=
  (Vpre c z.1 i z.2, gradient (Vpre c z.1 i) z.2)

lemma measurable_simZero (c : Consts) (i : Lvl n) : Measurable (simZero c i) := by
  have h := (contDiff_Vpre_joint (n := n) c (i : ℕ)).continuous.measurable.prodMk
    (measurable_gradient_Vpre (n := n) c (i : ℕ))
  exact h

lemma simZero_congr (c : Consts) {i : Lvl n} {Ξ Ξ' : Coef n}
    (h : ∀ k : CIdx n, k.1.1 < i → Ξ k = Ξ' k) (x : Point (dn n)) :
    simZero c i (Ξ, x) = simZero c i (Ξ', x) := by
  have hV : Vpre c Ξ i = Vpre c Ξ' i := Vpre_congr c fun k hk => h k (Fin.lt_def.2 hk)
  show (Vpre c Ξ i x, gradient (Vpre c Ξ i) x) = (Vpre c Ξ' i x, gradient (Vpre c Ξ' i) x)
  rw [hV]

/-! ## Lemma 4.5 -/

/-- **Lemma 4.5.** -/
theorem lemma_4_5_main :
    ForChosenConstants fun c => ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ i : Lvl n,
      (∀ (Ξ : Coef n) (x : Point (dn n)), 0 < gate c Ξ i x →
        Ccut i x = 1 ∧ ∀ p : Deg n, |energy Ξ i p x + beta c n i| < epsG * beta c n i) ∧
      (∀ (Ξ : Coef n) (x : Point (dn n)),
        (∀ j : Lvl n, i ≤ j → Jcut (‖blk x j‖ / Real.sqrt n) = 1) →
        (∀ p : Deg n, |energy Ξ i p x + beta c n i| ≤ 1 / 4 * epsG * beta c n i) →
        gate c Ξ i x = 1) ∧
      (∀ (Ξ : Coef n) (x : Point (dn n)), gateProd c Ξ i x = 0 →
        gradient (gateProd c Ξ i) x = 0 ∧ Vpre c Ξ (i + 1) x = Vpre c Ξ i x ∧
        gradient (Vpre c Ξ (i + 1)) x = gradient (Vpre c Ξ i) x) ∧
      (∃ sim : Coef n × Point (dn n) × (ℝ × Point (dn n)) → ℝ × Point (dn n),
        Measurable sim ∧
        (∀ Ξ Ξ' : Coef n, (∀ k : CIdx n, k.1.1 < i → Ξ k = Ξ' k) →
          ∀ x r, sim (Ξ, x, r) = sim (Ξ', x, r)) ∧
        ∀ (Ξ : Coef n) (x : Point (dn n)), 0 < gateProd c Ξ i x →
          sim (Ξ, x, (field Ξ i x, gradient (field Ξ i) x)) =
            (Vpre c Ξ (i + 1) x, gradient (Vpre c Ξ (i + 1)) x)) ∧
      (∃ sim0 : Coef n × Point (dn n) → ℝ × Point (dn n),
        Measurable sim0 ∧
        (∀ Ξ Ξ' : Coef n, (∀ k : CIdx n, k.1.1 < i → Ξ k = Ξ' k) →
          ∀ x, sim0 (Ξ, x) = sim0 (Ξ', x)) ∧
        ∀ (Ξ : Coef n) (x : Point (dn n)), gateProd c Ξ i x = 0 →
          sim0 (Ξ, x) = (Vpre c Ξ (i + 1) x, gradient (Vpre c Ξ (i + 1)) x)) := by
  refine ⟨0, fun Cf _ _ => ⟨0, fun Cg hCg _ => ⟨1, one_pos, 1, one_pos,
    fun eta lam hη _ _ hlam _ _ _ => ⟨0, fun n _ i => ?_⟩⟩⟩⟩
  have hβ : 0 < beta ⟨Cf, Cg, eta, lam⟩ n i := beta_pos ⟨Cf, Cg, eta, lam⟩ hCg hη hlam n i
  refine ⟨fun Ξ x h => gate_pos_imp _ hβ h, fun Ξ x hJ he => gate_eq_one_of _ hβ hJ he,
    fun Ξ x h => inactive_level _ Ξ i h, ?_, ?_⟩
  · exact ⟨simMap ⟨Cf, Cg, eta, lam⟩ i, measurable_simMap _ i,
      fun Ξ Ξ' h x r => simMap_congr _ h x r, fun Ξ x _ => simMap_eq _ Ξ i x⟩
  · refine ⟨simZero ⟨Cf, Cg, eta, lam⟩ i, measurable_simZero _ i,
      fun Ξ Ξ' h x => simZero_congr _ h x, fun Ξ x h => ?_⟩
    obtain ⟨_, h2, h3⟩ := inactive_level ⟨Cf, Cg, eta, lam⟩ Ξ i h
    show (Vpre ⟨Cf, Cg, eta, lam⟩ Ξ i x, gradient (Vpre ⟨Cf, Cg, eta, lam⟩ Ξ i) x) = _
    rw [h2, h3]

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Prop42.Arith ====================

section

/-!
# Proposition 4.2: the parameter bounds

Zhou, Suzuki, arXiv:2611.05813, Proposition 4.2 (3) and the last two assertions (pp. 27, 29–30):
the amplitudes `β_i` decrease, `log S_0 = O((log n)^{2/3})` and `min a_{i,p} = n^{-o(1)}`.
(The bound `β_h ≥ n^{-1/16}` is `eventually_beta_ge`.)

By (18), `β_0 = η_* λ` and, for `i ≥ 1`, `β_i = η_* λ / s_i` with `s_1 = D_0 / β_0` and
`s_{i+1} = s_i + D_i / β_i`. Since `D_i ≥ 1 > β_0`, the sequence decreases.
-/

open Filter

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

/-! ## The amplitudes decrease -/

/-- `D_j ≥ 1`. -/
lemma one_le_DD (c : Consts) (hCg : 1 ≤ c.Cg) (n j : ℕ) : 1 ≤ DD c n j := by
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - j + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmh : m ≤ hh n + 1 := by omega
  obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ, Sr = ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨hS1, hS⟩ := sumK_bounds n hm1 hmh
  rw [← hSr] at hS1 hS
  have hP1 : (1 : ℝ) ≤ (PP n : ℝ) := by
    rw [PP_cast]
    exact one_le_pow₀ hQ1
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hL1 : (1 : ℝ) / 2 ≤ Real.log (2 * PP n) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hL2 : (1 : ℝ) / 2 ≤ Real.log (2 * PP n * Sr) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by
      have h1 := mul_le_mul hP1 hS1 zero_le_one (by linarith : (0 : ℝ) ≤ (PP n : ℝ))
      linarith))
  have hsq : (1 : ℝ) / 2 ≤ Real.sqrt (Real.log (2 * PP n)) := by
    have h1 : Real.sqrt ((1 / 2 : ℝ) ^ 2) ≤ Real.sqrt (Real.log (2 * PP n)) :=
      Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hDD : DD c n j = c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 *
      Sr ^ 3 * Real.log (2 * PP n * Sr) := by
    unfold DD epsG
    rw [hSr, hm]
    ring
  have hP5 : (1 : ℝ) ≤ (PP n : ℝ) ^ 5 := one_le_pow₀ hP1
  have hS3 : (1 : ℝ) ≤ Sr ^ 3 := one_le_pow₀ hS1
  rw [hDD]
  have hx : (1 : ℝ) ≤ c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCg hP5) hmR
  have hy : (50 : ℝ) ≤ c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 := by
    have h1 := mul_le_mul hx hsq (by norm_num) (by linarith)
    linarith
  have hz : (50 : ℝ) ≤ c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 *
      Sr ^ 3 := by
    have h1 := mul_le_mul hy hS3 zero_le_one (by linarith)
    linarith
  have hw := mul_le_mul hz hL2 (by norm_num) (by linarith)
  linarith

lemma betaAux_succ_fst (c : Consts) (n i : ℕ) :
    (betaAux c n (i + 1)).1 = c.eta * lamN c n * ((betaAux c n (i + 1)).2)⁻¹ := rfl

lemma betaAux_succ_snd (c : Consts) (n i : ℕ) :
    (betaAux c n (i + 1)).2 = (betaAux c n i).2 + DD c n i / (betaAux c n i).1 := rfl

lemma betaAux_snd_pos (c : Consts) (n : ℕ) (hθ0 : 0 < c.eta * lamN c n)
    (hD : ∀ j, 0 < DD c n j) (i : ℕ) : 0 < (betaAux c n (i + 1)).2 := by
  induction i with
  | zero =>
    have e : (betaAux c n (0 + 1)).2 = 0 + DD c n 0 / (c.eta * lamN c n) := rfl
    rw [e, zero_add]
    exact div_pos (hD 0) hθ0
  | succ i ih =>
    rw [betaAux_succ_snd, betaAux_succ_fst]
    exact add_pos ih (div_pos (hD _) (mul_pos hθ0 (inv_pos.2 ih)))

/-- **Proposition 4.2 (3), first part.** The amplitudes decrease. -/
theorem beta_succ_lt (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) (n i : ℕ) : beta c n (i + 1) < beta c n i := by
  have hlamN : 0 < lamN c n := div_pos hlam (by positivity)
  have hθ0 : 0 < c.eta * lamN c n := mul_pos hη hlamN
  have hD : ∀ j, 0 < DD c n j := fun j => (DD_le c hCg n j).1
  cases i with
  | zero =>
    have e1 : beta c n (0 + 1) = c.eta * lamN c n * (0 + DD c n 0 / (c.eta * lamN c n))⁻¹ := rfl
    have e0 : beta c n 0 = c.eta * lamN c n := rfl
    have hlamN1 : lamN c n ≤ 1 / 2 := by
      unfold lamN
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ ((hh n : ℝ) + 1) ^ 2 := by
        have h2 : (0 : ℝ) ≤ (hh n : ℝ) := Nat.cast_nonneg _
        exact one_le_pow₀ (by linarith)
      linarith
    have hθ1 : c.eta * lamN c n < 1 := by
      have h1 : c.eta * lamN c n ≤ 1 * (1 / 2) := mul_le_mul hη1 hlamN1 hlamN.le zero_le_one
      linarith
    have h1D := one_le_DD c hCg n 0
    rw [e1, e0, zero_add, inv_div, ← mul_div_assoc, div_lt_iff₀ (hD 0)]
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hθ1 h1D) hθ0
  | succ i =>
    have hs := betaAux_snd_pos c n hθ0 hD i
    have hs' := betaAux_snd_pos c n hθ0 hD (i + 1)
    have e1 : beta c n (i + 1 + 1) = c.eta * lamN c n * ((betaAux c n (i + 1 + 1)).2)⁻¹ := rfl
    have e0 : beta c n (i + 1) = c.eta * lamN c n * ((betaAux c n (i + 1)).2)⁻¹ := rfl
    have hlt : (betaAux c n (i + 1)).2 < (betaAux c n (i + 1 + 1)).2 := by
      rw [betaAux_succ_snd c n (i + 1)]
      have hβ : 0 < (betaAux c n (i + 1)).1 := by
        rw [betaAux_succ_fst]
        exact mul_pos hθ0 (inv_pos.2 hs)
      have h1 := div_pos (hD (i + 1)) hβ
      linarith
    rw [e1, e0]
    exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ hs' hs).2 hlt) hθ0

/-! ## `log S_0` and the amplitudes `a_{i,p}` -/

/-- `log S_0 ≤ (log n)^{2/3}` for large `n`. -/
theorem eventually_log_S0_le :
    ∀ᶠ n : ℕ in atTop, Real.log (S n 0) ≤ 1 * Real.log n ^ ((2 : ℝ) / 3) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop 32] with n ht
  have hQ := QQ_two_le n
  have hScast : (S n 0 : ℝ) = ∑ k ∈ Finset.range (hh n + 1), (KK n : ℝ) ^ k := by
    unfold S
    simp
  obtain ⟨hS1, hS⟩ := sumK_bounds n (m := hh n + 1) (by omega) le_rfl
  rw [← hScast] at hS1 hS
  have h1 : Real.log (S n 0) ≤ ((74 * (hh n + 1) : ℕ) : ℝ) * Real.log (QQ n) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hS
  have hlogQ : Real.log (QQ n) = ((hh n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [QQ_cast, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hh1 : (hh n : ℝ) + 1 ≤ tt n / 16 := by linarith [hh_le n]
  have hh0 : (0 : ℝ) ≤ (hh n : ℝ) + 1 := by positivity
  have htt : Real.log n ^ ((2 : ℝ) / 3) = tt n ^ 2 := by
    unfold tt
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_natCast_nonneg n)]
    norm_num
  rw [one_mul, htt]
  have h2 : ((hh n : ℝ) + 1) ^ 2 ≤ (tt n / 16) ^ 2 := pow_le_pow_left₀ hh0 hh1 2
  calc Real.log (S n 0) ≤ ((74 * (hh n + 1) : ℕ) : ℝ) * Real.log (QQ n) := h1
    _ = 74 * ((hh n : ℝ) + 1) ^ 2 * Real.log 2 := by
        rw [hlogQ]
        push_cast
        ring
    _ ≤ 74 * (tt n / 16) ^ 2 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hlog2 hlog20 (by positivity)
    _ ≤ tt n ^ 2 := by
        have h3 := sq_nonneg (tt n)
        have e : 74 * (tt n / 16) ^ 2 * 1 = 74 / 256 * tt n ^ 2 := by ring
        rw [e]
        linarith

/-- `a_{i,p} ≥ n^{-ε}` for large `n`. -/
theorem eventually_aa_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Lvl n) (p : Deg n), (n : ℝ) ^ (-ε) ≤ aa n i p := by
  filter_upwards [eventually_QQ_pow_le 322 (half_pos hε),
    eventually_QQ_pow_hh_le 222 (half_pos hε), eventually_ge_atTop 1] with n h1 h2 hn i p
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ := QQ_two_le n
  have hQ0 : (0 : ℝ) < (QQ n : ℝ) := by linarith
  have hpow : (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ (n : ℝ) ^ ε := by
    rw [pow_add]
    calc (QQ n : ℝ) ^ 322 * (QQ n : ℝ) ^ (222 * (hh n + 1))
        ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
          mul_le_mul h1 h2 (pow_pos hQ0 _).le (Real.rpow_nonneg hn0.le _)
      _ = (n : ℝ) ^ ε := by
          rw [← Real.rpow_add hn0]
          congr 1
          ring
  calc (n : ℝ) ^ (-ε) = 1 / (n : ℝ) ^ ε := by rw [Real.rpow_neg hn0.le, one_div]
    _ ≤ 1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) :=
        one_div_le_one_div_of_le (pow_pos hQ0 _) hpow
    _ ≤ aa n i p := aa_ge n i p

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Prop42.Line ====================

section

/-!
# First and second derivatives of functions of one variable (Fact 5 and the gate)

Zhou, Suzuki, arXiv:2611.05813, proof of Proposition 4.2 (2) (pp. 28–29). The source bounds
gradients and Hessians of products and compositions (Fact 5, and the function
`M = τ^{-1} log Σ_p 2 cosh(τ z_p)` of the gate). Here the same bounds are stated for functions of
one real variable, at the point `0`; they are applied to the restrictions of the fields, gates and
loads to a curve.

* `F5 f a`: `f` is `C²`, `|f(0)| ≤ 1`, `|f'(0)| ≤ a`, `|f''(0)| ≤ a²`. Products add the
  parameters (Fact 5).
* Composition with a function whose first two derivatives are bounded.
* `|M'(0)| ≤ max |z_p'(0)|` and `|M''(0)| ≤ max |z_p''(0)| + 2 τ max |z_p'(0)|²`.
* A `C^∞` function that is constant to the left of `A` and to the right of `B` has bounded first
  and second derivatives.
-/

open scoped Topology ContDiff

namespace SampQueryLB.Dev.Prop42

/-! ## Products and compositions -/

section Calc

variable {f g ρ : ℝ → ℝ}

lemma abs_add3 (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

lemma hasDerivAt_c2 (hf : ContDiff ℝ 2 f) (t : ℝ) : HasDerivAt f (deriv f t) t :=
  (hf.differentiable (by norm_num) t).hasDerivAt

lemma hasDerivAt_deriv_c2 (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  (hf.differentiable_deriv_two t).hasDerivAt

lemma deriv_mul_c2 (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (fun t => f t * g t) = fun t => deriv f t * g t + f t * deriv g t :=
  funext fun t => by
    have h : HasDerivAt (fun t => f t * g t) (deriv f t * g t + f t * deriv g t) t :=
      (hasDerivAt_c2 hf t).mul (hasDerivAt_c2 hg t)
    exact h.deriv

lemma d2_mul (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (deriv fun t => f t * g t) 0 =
      deriv (deriv f) 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0 := by
  have h1 : HasDerivAt (fun t => deriv f t * g t)
      (deriv (deriv f) 0 * g 0 + deriv f 0 * deriv g 0) 0 :=
    (hasDerivAt_deriv_c2 hf 0).mul (hasDerivAt_c2 hg 0)
  have h2 : HasDerivAt (fun t => f t * deriv g t)
      (deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0) 0 :=
    (hasDerivAt_c2 hf 0).mul (hasDerivAt_deriv_c2 hg 0)
  have h3 : HasDerivAt (fun t => deriv f t * g t + f t * deriv g t)
      (deriv (deriv f) 0 * g 0 + deriv f 0 * deriv g 0 +
        (deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0)) 0 := h1.add h2
  rw [deriv_mul_c2 hf hg, h3.deriv]
  ring

lemma deriv_comp_c2 (hρ : ContDiff ℝ 2 ρ) (hf : ContDiff ℝ 2 f) :
    deriv (fun t => ρ (f t)) = fun t => deriv ρ (f t) * deriv f t :=
  funext fun t => by
    have h : HasDerivAt (fun t => ρ (f t)) (deriv ρ (f t) * deriv f t) t :=
      (hasDerivAt_c2 hρ (f t)).comp t (hasDerivAt_c2 hf t)
    exact h.deriv

lemma d2_comp (hρ : ContDiff ℝ 2 ρ) (hf : ContDiff ℝ 2 f) :
    deriv (deriv fun t => ρ (f t)) 0 =
      deriv (deriv ρ) (f 0) * deriv f 0 ^ 2 + deriv ρ (f 0) * deriv (deriv f) 0 := by
  have h1 : HasDerivAt (fun t => deriv ρ (f t)) (deriv (deriv ρ) (f 0) * deriv f 0) 0 :=
    (hasDerivAt_deriv_c2 hρ (f 0)).comp 0 (hasDerivAt_c2 hf 0)
  have h2 : HasDerivAt (fun t => deriv ρ (f t) * deriv f t)
      (deriv (deriv ρ) (f 0) * deriv f 0 * deriv f 0 + deriv ρ (f 0) * deriv (deriv f) 0) 0 :=
    h1.mul (hasDerivAt_deriv_c2 hf 0)
  rw [deriv_comp_c2 hρ hf, h2.deriv]
  ring

lemma deriv_const_mul_c2 (c : ℝ) (hf : ContDiff ℝ 2 f) :
    deriv (fun t => c * f t) = fun t => c * deriv f t :=
  funext fun t => by
    have h : HasDerivAt (fun t => c * f t) (c * deriv f t) t := (hasDerivAt_c2 hf t).const_mul c
    exact h.deriv

lemma d2_const_mul (c : ℝ) (hf : ContDiff ℝ 2 f) :
    deriv (deriv fun t => c * f t) 0 = c * deriv (deriv f) 0 := by
  have h : HasDerivAt (fun t => c * deriv f t) (c * deriv (deriv f) 0) 0 :=
    (hasDerivAt_deriv_c2 hf 0).const_mul c
  rw [deriv_const_mul_c2 c hf, h.deriv]

lemma hasDerivAt_finset_sum' {ι : Type*} (s : Finset ι) (A : ι → ℝ → ℝ) (A' : ι → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, A i y) (∑ i ∈ s, A' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 : HasDerivAt (fun y => A i y + ∑ j ∈ s, A j y) (A' i + ∑ j ∈ s, A' j) x := h1.add h2
    have e : (fun y => ∑ j ∈ insert i s, A j y) = fun y => A i y + ∑ j ∈ s, A j y :=
      funext fun y => Finset.sum_insert hi
    rw [e, Finset.sum_insert hi]
    exact h3

/-- Functions that agree near `0` have the same value and the same first two derivatives at
`0`. -/
lemma jet_congr (h : f =ᶠ[nhds 0] g) :
    f 0 = g 0 ∧ deriv f 0 = deriv g 0 ∧ deriv (deriv f) 0 = deriv (deriv g) 0 :=
  ⟨h.eq_of_nhds, h.deriv_eq, h.deriv.deriv_eq⟩

/-- Composition with a function whose first two derivatives are bounded by `c`. -/
lemma comp_bounds (hρ : ContDiff ℝ 2 ρ) (hf : ContDiff ℝ 2 f) {c a a2 : ℝ}
    (hc1 : ∀ r, |deriv ρ r| ≤ c) (hc2 : ∀ r, |deriv (deriv ρ) r| ≤ c)
    (h1 : |deriv f 0| ≤ a) (h2 : |deriv (deriv f) 0| ≤ a2) :
    |deriv (fun t => ρ (f t)) 0| ≤ c * a ∧
      |deriv (deriv fun t => ρ (f t)) 0| ≤ c * a ^ 2 + c * a2 := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc1 0)
  have ha0 : 0 ≤ a := (abs_nonneg _).trans h1
  constructor
  · rw [deriv_comp_c2 hρ hf]
    show |deriv ρ (f 0) * deriv f 0| ≤ c * a
    rw [abs_mul]
    exact mul_le_mul (hc1 _) h1 (abs_nonneg _) hc0
  · rw [d2_comp hρ hf]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow]
      exact mul_le_mul (hc2 _) (pow_le_pow_left₀ (abs_nonneg _) h1 2) (by positivity) hc0
    · rw [abs_mul]
      exact mul_le_mul (hc1 _) h2 (abs_nonneg _) hc0

end Calc

/-! ## Fact 5 -/

/-- `f` is `C²` with `|f(0)| ≤ 1`, `|f'(0)| ≤ a` and `|f''(0)| ≤ a²`. -/
structure F5 (f : ℝ → ℝ) (a : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  val : |f 0| ≤ 1
  der1 : |deriv f 0| ≤ a
  der2 : |deriv (deriv f) 0| ≤ a ^ 2

namespace F5

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma nonneg (h : F5 f a) : 0 ≤ a := (abs_nonneg _).trans h.der1

lemma mono (h : F5 f a) (hab : a ≤ b) : F5 f b :=
  ⟨h.smooth, h.val, h.der1.trans hab, h.der2.trans (pow_le_pow_left₀ h.nonneg hab 2)⟩

lemma one : F5 (fun _ : ℝ => (1 : ℝ)) 0 := by
  refine ⟨contDiff_const, by simp, by simp, ?_⟩
  have h : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := funext fun t => deriv_const t 1
  rw [h]
  simp

/-- **Fact 5.** The parameters add under products. -/
lemma mul (hf : F5 f a) (hg : F5 g b) : F5 (fun t => f t * g t) (a + b) where
  smooth := hf.smooth.mul hg.smooth
  val := by
    show |f 0 * g 0| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ hf.val (abs_nonneg _) hg.val
  der1 := by
    rw [deriv_mul_c2 hf.smooth hg.smooth]
    show |deriv f 0 * g 0 + f 0 * deriv g 0| ≤ a + b
    have h1 : |deriv f 0 * g 0| ≤ a * 1 := by
      rw [abs_mul]
      exact mul_le_mul hf.der1 hg.val (abs_nonneg _) hf.nonneg
    have h2 : |f 0 * deriv g 0| ≤ 1 * b := by
      rw [abs_mul]
      exact mul_le_mul hf.val hg.der1 (abs_nonneg _) zero_le_one
    have h3 := abs_add_le (deriv f 0 * g 0) (f 0 * deriv g 0)
    linarith
  der2 := by
    rw [d2_mul hf.smooth hg.smooth]
    have ha := hf.nonneg
    have hb := hg.nonneg
    have h1 : |deriv (deriv f) 0 * g 0| ≤ a ^ 2 * 1 := by
      rw [abs_mul]
      exact mul_le_mul hf.der2 hg.val (abs_nonneg _) (sq_nonneg a)
    have h2 : |2 * deriv f 0 * deriv g 0| ≤ 2 * a * b := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf.der1 zero_le_two) hg.der1 (abs_nonneg _)
        (mul_nonneg zero_le_two ha)
    have h3 : |f 0 * deriv (deriv g) 0| ≤ 1 * b ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul hf.val hg.der2 (abs_nonneg _) zero_le_one
    have h4 := abs_add3 (deriv (deriv f) 0 * g 0) (2 * deriv f 0 * deriv g 0)
      (f 0 * deriv (deriv g) 0)
    have h5 : (a + b) ^ 2 = a ^ 2 * 1 + 2 * a * b + 1 * b ^ 2 := by ring
    rw [h5]
    linarith

lemma prod {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (A : ι → ℝ)
    (h : ∀ i ∈ s, F5 (F i) (A i)) : F5 (fun t => ∏ i ∈ s, F i t) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F5.one
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := h1.mul h2
    have e : (fun t => ∏ j ∈ insert i s, F j t) = fun t => F i t * ∏ j ∈ s, F j t :=
      funext fun t => Finset.prod_insert hi
    rw [e, Finset.sum_insert hi]
    exact h3

/-- A `C²` function that agrees with an `F5` function near `0`. -/
lemma congr (hg : ContDiff ℝ 2 g) (h : g =ᶠ[nhds 0] f) (hf : F5 f a) : F5 g a := by
  obtain ⟨e0, e1, e2⟩ := jet_congr h
  exact ⟨hg, by rw [e0]; exact hf.val, by rw [e1]; exact hf.der1, by rw [e2]; exact hf.der2⟩

/-- A `C²` function that vanishes near `0`. -/
lemma of_eventually_zero (hg : ContDiff ℝ 2 g) (h : g =ᶠ[nhds 0] fun _ => 0) {a : ℝ}
    (ha : 0 ≤ a) : F5 g a := by
  obtain ⟨e0, e1, e2⟩ := jet_congr h
  have hd : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun t => deriv_const t 0
  refine ⟨hg, ?_, ?_, ?_⟩
  · rw [e0, abs_zero]
    exact zero_le_one
  · rw [e1, deriv_const, abs_zero]
    exact ha
  · rw [e2, hd, deriv_const, abs_zero]
    positivity

/-- Composition of a function bounded by `1`, with first two derivatives bounded by `c`, with a
function of derivatives `≤ a`, `≤ a2`. -/
lemma comp {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hf : ContDiff ℝ 2 f) {c a1 a2 A : ℝ}
    (hb : ∀ r, |ρ r| ≤ 1) (hc1 : ∀ r, |deriv ρ r| ≤ c) (hc2 : ∀ r, |deriv (deriv ρ) r| ≤ c)
    (h1 : |deriv f 0| ≤ a1) (h2 : |deriv (deriv f) 0| ≤ a2) (hA1 : c * a1 ≤ A)
    (hA2 : c * a1 ^ 2 + c * a2 ≤ A ^ 2) : F5 (fun t => ρ (f t)) A := by
  obtain ⟨h3, h4⟩ := comp_bounds hρ hf hc1 hc2 h1 h2
  have hcomp : ContDiff ℝ 2 (fun t => ρ (f t)) := hρ.comp hf
  exact ⟨hcomp, hb _, h3.trans hA1, h4.trans hA2⟩

end F5

/-! ## Bounded derivatives -/

/-- A smooth function that is constant to the left of `A` and to the right of `B` has bounded
first and second derivatives. -/
lemma exists_deriv_bound {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {A B cl cr : ℝ}
    (hl : ∀ r, r < A → ρ r = cl) (hr : ∀ r, B < r → ρ r = cr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |deriv ρ r| ≤ C ∧ |deriv (deriv ρ) r| ≤ C := by
  have hρ1 : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
  have hρ2 : ContDiff ℝ ∞ (deriv (deriv ρ)) := (contDiff_infty_iff_deriv.1 hρ1).2
  have hout : ∀ r, r ∉ Set.Icc A B → deriv ρ r = 0 ∧ deriv (deriv ρ) r = 0 := by
    intro r hrn
    have hcases : r < A ∨ B < r := by
      by_contra hcon
      exact hrn ⟨not_lt.1 fun h => hcon (Or.inl h), not_lt.1 fun h => hcon (Or.inr h)⟩
    have hev : ∃ c : ℝ, ρ =ᶠ[nhds r] fun _ => c := by
      rcases hcases with h | h
      · exact ⟨cl, Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy => hl y hy⟩
      · exact ⟨cr, Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy => hr y hy⟩
    obtain ⟨c, hc⟩ := hev
    have hd : deriv (fun _ : ℝ => c) = fun _ => 0 := funext fun t => deriv_const t c
    constructor
    · rw [hc.deriv_eq, deriv_const]
    · rw [hc.deriv.deriv_eq, hd, deriv_const]
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρ1.continuous.continuousOn (s := Set.Icc A B))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρ2.continuous.continuousOn (s := Set.Icc A B))
  refine ⟨max (max C1 C2) 0, le_max_right _ _, fun r => ?_⟩
  by_cases hrI : r ∈ Set.Icc A B
  · have h1 := hC1 r hrI
    have h2 := hC2 r hrI
    rw [Real.norm_eq_abs] at h1 h2
    exact ⟨h1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      h2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · obtain ⟨h1, h2⟩ := hout r hrI
    rw [h1, h2, abs_zero]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

/-! ## The function `M = τ^{-1} log Σ_p 2 cosh(τ z_p)` -/

lemma abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [Real.abs_sinh, ← Real.cosh_abs x]
  exact (Real.sinh_lt_cosh _).le

/-- `|M'(0)| ≤ m₁` and `|M''(0)| ≤ m₂ + 2 τ m₁²` when `|z_p'(0)| ≤ m₁`, `|z_p''(0)| ≤ m₂`. -/
theorem logsumcosh_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {τ : ℝ} (hτ : 0 < τ)
    (z : ι → ℝ → ℝ) (hz : ∀ p, ContDiff ℝ 2 (z p)) {m1 m2 : ℝ}
    (h1 : ∀ p, |deriv (z p) 0| ≤ m1) (h2 : ∀ p, |deriv (deriv (z p)) 0| ≤ m2) :
    ContDiff ℝ 2 (fun t => (1 / τ) * Real.log (∑ p, 2 * Real.cosh (τ * z p t))) ∧
      |deriv (fun t => (1 / τ) * Real.log (∑ p, 2 * Real.cosh (τ * z p t))) 0| ≤ m1 ∧
      |deriv (deriv fun t => (1 / τ) * Real.log (∑ p, 2 * Real.cosh (τ * z p t))) 0| ≤
        m2 + 2 * τ * m1 ^ 2 := by
  obtain ⟨p0⟩ := (inferInstance : Nonempty ι)
  have hm1 : 0 ≤ m1 := (abs_nonneg _).trans (h1 p0)
  have hm2 : 0 ≤ m2 := (abs_nonneg _).trans (h2 p0)
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun t => ∑ p, 2 * Real.cosh (τ * z p t) := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ → ℝ, S1 = fun t =>
      ∑ p, 2 * (Real.sinh (τ * z p t) * (τ * deriv (z p) t)) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = ∑ p, 2 * (Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) *
      (τ * deriv (z p) 0) + Real.sinh (τ * z p 0) * (τ * deriv (deriv (z p)) 0)) := ⟨_, rfl⟩
  have hSpos : ∀ t, 0 < S t := fun t => by
    rw [hS]
    exact Finset.sum_pos (fun p _ => mul_pos two_pos (Real.cosh_pos _)) Finset.univ_nonempty
  have hSc : ContDiff ℝ 2 S := by
    rw [hS]
    exact ContDiff.sum fun p _ => contDiff_const.mul ((contDiff_const.mul (hz p)).cosh)
  have hSd : ∀ t, HasDerivAt S (S1 t) t := by
    intro t
    rw [hS, hS1]
    exact hasDerivAt_finset_sum' Finset.univ (fun p y => 2 * Real.cosh (τ * z p y))
      (fun p => 2 * (Real.sinh (τ * z p t) * (τ * deriv (z p) t))) t
      fun p _ => (((hasDerivAt_c2 (hz p) t).const_mul τ).cosh).const_mul 2
  have hS1d : HasDerivAt S1 S2 0 := by
    rw [hS1, hS2]
    exact hasDerivAt_finset_sum' Finset.univ
      (fun p y => 2 * (Real.sinh (τ * z p y) * (τ * deriv (z p) y)))
      (fun p => 2 * (Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) * (τ * deriv (z p) 0) +
        Real.sinh (τ * z p 0) * (τ * deriv (deriv (z p)) 0))) 0
      fun p _ => ((((hasDerivAt_c2 (hz p) 0).const_mul τ).sinh).mul
        ((hasDerivAt_deriv_c2 (hz p) 0).const_mul τ)).const_mul 2
  have hLd : ∀ t, HasDerivAt (fun t => Real.log (S t)) (S1 t / S t) t := fun t =>
    (hSd t).log (hSpos t).ne'
  have hMc : ContDiff ℝ 2 (fun t => (1 / τ) * Real.log (S t)) :=
    contDiff_const.mul (hSc.log fun t => (hSpos t).ne')
  have hMd : ∀ t, HasDerivAt (fun t => (1 / τ) * Real.log (S t)) ((1 / τ) * (S1 t / S t)) t :=
    fun t => (hLd t).const_mul (1 / τ)
  have hMfun : deriv (fun t => (1 / τ) * Real.log (S t)) = fun t => (1 / τ) * (S1 t / S t) :=
    funext fun t => (hMd t).deriv
  have hq : HasDerivAt (fun t => S1 t / S t) ((S2 * S 0 - S1 0 * S1 0) / S 0 ^ 2) 0 :=
    hS1d.div (hSd 0) (hSpos 0).ne'
  have hM2 : HasDerivAt (fun t => (1 / τ) * (S1 t / S t))
      ((1 / τ) * ((S2 * S 0 - S1 0 * S1 0) / S 0 ^ 2)) 0 := hq.const_mul (1 / τ)
  -- the bounds
  have hS0 := hSpos 0
  have hb1 : |S1 0| ≤ τ * m1 * S 0 := by
    rw [hS1, hS]
    show |∑ p, 2 * (Real.sinh (τ * z p 0) * (τ * deriv (z p) 0))| ≤
      τ * m1 * ∑ p, 2 * Real.cosh (τ * z p 0)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hτ]
    have h3 := abs_sinh_le_cosh (τ * z p 0)
    have h4 : |Real.sinh (τ * z p 0)| * (τ * |deriv (z p) 0|) ≤
        Real.cosh (τ * z p 0) * (τ * m1) :=
      mul_le_mul h3 (mul_le_mul_of_nonneg_left (h1 p) hτ.le) (by positivity)
        (Real.cosh_pos _).le
    linarith
  have hb2 : |S2| ≤ (τ ^ 2 * m1 ^ 2 + τ * m2) * S 0 := by
    rw [hS2, hS]
    show |∑ p, 2 * (Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) * (τ * deriv (z p) 0) +
        Real.sinh (τ * z p 0) * (τ * deriv (deriv (z p)) 0))| ≤
      (τ ^ 2 * m1 ^ 2 + τ * m2) * ∑ p, 2 * Real.cosh (τ * z p 0)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    have hc := Real.cosh_pos (τ * z p 0)
    have h3 := abs_sinh_le_cosh (τ * z p 0)
    have h5 : |Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) * (τ * deriv (z p) 0)| ≤
        Real.cosh (τ * z p 0) * (τ ^ 2 * m1 ^ 2) := by
      have e : Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) * (τ * deriv (z p) 0) =
          Real.cosh (τ * z p 0) * (τ ^ 2 * deriv (z p) 0 ^ 2) := by ring
      rw [e, abs_mul, abs_of_pos hc, abs_mul, abs_of_nonneg (sq_nonneg τ), abs_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (h1 p) 2) (sq_nonneg τ)) hc.le
    have h6 : |Real.sinh (τ * z p 0) * (τ * deriv (deriv (z p)) 0)| ≤
        Real.cosh (τ * z p 0) * (τ * m2) := by
      rw [abs_mul, abs_mul, abs_of_pos hτ]
      exact mul_le_mul h3 (mul_le_mul_of_nonneg_left (h2 p) hτ.le) (by positivity) hc.le
    rw [abs_mul, abs_two]
    have h7 := abs_add_le (Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) * (τ * deriv (z p) 0))
      (Real.sinh (τ * z p 0) * (τ * deriv (deriv (z p)) 0))
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hS] at hMc
    exact hMc
  · have e : deriv (fun t => (1 / τ) * Real.log (S t)) 0 = (1 / τ) * (S1 0 / S 0) := (hMd 0).deriv
    rw [hS] at e
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / τ), abs_div]
    have hS0' : |(fun t => ∑ p, 2 * Real.cosh (τ * z p t)) 0| = S 0 := by
      rw [hS]
      exact abs_of_pos (by rw [hS] at hS0; exact hS0)
    rw [hS0', one_div, inv_mul_le_iff₀ hτ, div_le_iff₀ hS0]
    linarith
  · have e : deriv (deriv fun t => (1 / τ) * Real.log (S t)) 0 =
        (1 / τ) * ((S2 * S 0 - S1 0 * S1 0) / S 0 ^ 2) := by
      rw [hMfun]
      exact hM2.deriv
    rw [hS] at e
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / τ), abs_div, abs_pow]
    have hS0' : |(fun t => ∑ p, 2 * Real.cosh (τ * z p t)) 0| = S 0 := by
      rw [hS]
      exact abs_of_pos (by rw [hS] at hS0; exact hS0)
    rw [hS0', one_div, inv_mul_le_iff₀ hτ, div_le_iff₀ (by positivity)]
    have h8 : |S2 * S 0 - S1 0 * S1 0| ≤ |S2| * S 0 + |S1 0| * |S1 0| := by
      have h9 := abs_sub (S2 * S 0) (S1 0 * S1 0)
      rw [abs_mul, abs_mul, abs_of_pos hS0] at h9
      exact h9
    have h10 : |S1 0| * |S1 0| ≤ (τ * m1 * S 0) * (τ * m1 * S 0) :=
      mul_le_mul hb1 hb1 (abs_nonneg _) (by positivity)
    have h11 : |S2| * S 0 ≤ (τ ^ 2 * m1 ^ 2 + τ * m2) * S 0 * S 0 :=
      mul_le_mul_of_nonneg_right hb2 hS0.le
    have h12 : |(S2 * (fun t => ∑ p, 2 * Real.cosh (τ * z p t)) 0 - S1 0 * S1 0)| =
        |S2 * S 0 - S1 0 * S1 0| := by rw [hS]
    rw [h12]
    linarith

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.Consts ====================

section

/-!
# Constants and parameters for the Hessian bounds

Zhou, Suzuki, arXiv:2611.05813, §4.1 and the proof of Proposition 4.2 (pp. 24–29).

* One constant `c₀` bounds the first two derivatives of `χ`, `J`, `g` and the second derivative
  of the truncation (each is constant outside a compact interval).
* `|phi| ≤ 2` for the truncation.
* `β_k ≤ β_0 = η_* λ ≤ λ ≤ 1/2` and `Σ_{j<k} D_j / β_j ≤ λ / β_k` (from (18)).
* `Σ_{p ∈ 𝒫} p^{-2} ≤ 1`.
-/

open scoped Topology

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate

/-! ## The fixed functions -/

lemma chiCut_of_ge {r : ℝ} (h : 1 ≤ r) : chiCut r = 0 := by
  rw [chiCut_eq, Gcut_of_nonpos (a := 1 - r) (by linarith), mul_zero]

lemma Jcut_of_ge {r : ℝ} (h : 0.925 ≤ r) : Jcut r = 0 := by
  rw [Jcut_eq, G2_of_nonpos (a := 0.925 - r) (by linarith), mul_zero]

lemma gCut_of_ge {t : ℝ} (h : 1 ≤ t) : gCut t = 0 := G2_of_nonpos (by linarith) _

lemma phiD_of_ge {s : ℝ} (h : 2 ≤ |s|) : phiD s = 0 := G2_of_nonpos (by linarith) _

lemma phiD_nonneg (s : ℝ) : 0 ≤ phiD s := G2_nonneg _ _

lemma phiD_le_one (s : ℝ) : phiD s ≤ 1 := G2_le_one _ _

/-- One constant bounds the first two derivatives of `χ`, `J`, `g` and the derivative of the
integrand of the truncation. -/
theorem exists_cut_const : ∃ c0 : ℝ, 0 ≤ c0 ∧
    (∀ r, |deriv chiCut r| ≤ c0 ∧ |deriv (deriv chiCut) r| ≤ c0) ∧
    (∀ r, |deriv Jcut r| ≤ c0 ∧ |deriv (deriv Jcut) r| ≤ c0) ∧
    (∀ r, |deriv gCut r| ≤ c0 ∧ |deriv (deriv gCut) r| ≤ c0) ∧
    (∀ r, |deriv phiD r| ≤ c0) := by
  obtain ⟨C1, h10, h1⟩ := exists_deriv_bound contDiff_chiCut (A := 0.65) (B := 1) (cl := 0)
    (cr := 0) (fun r hr => chiCut_of_le hr.le) (fun r hr => chiCut_of_ge hr.le)
  obtain ⟨C2, h20, h2⟩ := exists_deriv_bound contDiff_Jcut (A := 0.725) (B := 0.925) (cl := 0)
    (cr := 0) (fun r hr => Jcut_of_le hr.le) (fun r hr => Jcut_of_ge hr.le)
  obtain ⟨C3, h30, h3⟩ := exists_deriv_bound contDiff_gCut (A := 1 / 2) (B := 1) (cl := 1)
    (cr := 0) (fun r hr => gCut_eq_one hr.le) (fun r hr => gCut_of_ge hr.le)
  obtain ⟨C4, h40, h4⟩ := exists_deriv_bound contDiff_phiD (A := -2) (B := 2) (cl := 0)
    (cr := 0)
    (fun r hr => phiD_of_ge (by
      rw [abs_of_neg (by linarith)]
      linarith))
    (fun r hr => phiD_of_ge (by
      rw [abs_of_pos (by linarith)]
      linarith))
  refine ⟨C1 + C2 + C3 + C4, by linarith, fun r => ⟨?_, ?_⟩, fun r => ⟨?_, ?_⟩,
    fun r => ⟨?_, ?_⟩, fun r => ?_⟩
  · linarith [(h1 r).1]
  · linarith [(h1 r).2]
  · linarith [(h2 r).1]
  · linarith [(h2 r).2]
  · linarith [(h3 r).1]
  · linarith [(h3 r).2]
  · linarith [(h4 r).1]

/-! ## The truncation -/

lemma deriv_phiTrunc : deriv phiTrunc = phiD := funext fun t => (hasDerivAt_phiTrunc t).deriv

lemma phiTrunc_zero : phiTrunc 0 = 0 := by
  unfold phiTrunc
  exact intervalIntegral.integral_same

/-- `|phi| ≤ 2`. -/
lemma abs_phiTrunc_le (t : ℝ) : |phiTrunc t| ≤ 2 := by
  have hc : Continuous phiD := contDiff_phiD.continuous
  have hbound : ∀ a b : ℝ, |∫ s in a..b, phiD s| ≤ |b - a| := by
    intro a b
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
      (f := phiD) (fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (phiD_nonneg s)]
        exact phiD_le_one s)
    rw [Real.norm_eq_abs, one_mul] at h
    exact h
  have hint : ∀ a b : ℝ, IntervalIntegrable phiD MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hphi : ∀ u : ℝ, phiTrunc u = ∫ s in (0 : ℝ)..u, phiD s := fun u => rfl
  by_cases h1 : 2 ≤ t
  · have hz : ∫ s in (2 : ℝ)..t, phiD s = 0 := by
      have h0 : Set.EqOn phiD (fun _ => 0) (Set.uIcc 2 t) := by
        intro s hs
        rw [Set.uIcc_of_le h1] at hs
        exact phiD_of_ge (by
          rw [abs_of_nonneg (by linarith [hs.1])]
          exact hs.1)
      rw [intervalIntegral.integral_congr h0]
      simp
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 2) (hint 2 t)
    rw [hphi, ← hsplit, hz, add_zero]
    have h3 := hbound 0 2
    rw [sub_zero, abs_two] at h3
    exact h3
  · by_cases h2 : t ≤ -2
    · have hz : ∫ s in (-2 : ℝ)..t, phiD s = 0 := by
        have h0 : Set.EqOn phiD (fun _ => 0) (Set.uIcc (-2) t) := by
          intro s hs
          rw [Set.uIcc_of_ge h2] at hs
          exact phiD_of_ge (by
            rw [abs_of_nonpos (by linarith [hs.2])]
            linarith [hs.2])
        rw [intervalIntegral.integral_congr h0]
        simp
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 (-2)) (hint (-2) t)
      rw [hphi, ← hsplit, hz, add_zero]
      have h3 := hbound 0 (-2)
      rw [sub_zero, abs_neg, abs_two] at h3
      exact h3
    · have h3 := hbound 0 t
      rw [sub_zero] at h3
      rw [hphi]
      refine h3.trans ?_
      rw [abs_le]
      constructor <;> linarith [not_le.1 h1, not_le.1 h2]

/-! ## The amplitudes -/

section Beta

variable (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1) (hlam : 0 < c.lam)
  (hlam1 : c.lam ≤ 1 / 2) (n : ℕ)

include hlam in
lemma lamN_pos : 0 < lamN c n := div_pos hlam (by positivity)

include hlam1 in
lemma lamN_le_half : lamN c n ≤ 1 / 2 := by
  unfold lamN
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ ((hh n : ℝ) + 1) ^ 2 := by
    have h2 : (0 : ℝ) ≤ (hh n : ℝ) := Nat.cast_nonneg _
    exact one_le_pow₀ (by linarith)
  linarith

include hCg hη hη1 hlam hlam1 in
lemma beta_le_beta_zero (k : ℕ) : beta c n k ≤ beta c n 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (beta_succ_lt c hCg hη hη1 hlam hlam1 n k).le.trans ih

include hCg hη hη1 hlam hlam1 in
/-- `β_k ≤ λ`. -/
lemma beta_le_lamN (k : ℕ) : beta c n k ≤ lamN c n := by
  have h0 := beta_le_beta_zero c hCg hη hη1 hlam hlam1 n k
  have e : beta c n 0 = c.eta * lamN c n := rfl
  have hl := lamN_pos c hlam n
  rw [e] at h0
  have h1 : c.eta * lamN c n ≤ 1 * lamN c n := mul_le_mul_of_nonneg_right hη1 hl.le
  linarith

end Beta

variable {n : ℕ}

lemma filter_lt_succ (i : Lvl n) :
    Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ) + 1) =
      insert i (Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ))) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (Fin.ext h1)
  · rintro (h1 | h1)
    · rw [h1]
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt h1

lemma notMem_filter_lt (i : Lvl n) :
    i ∉ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ)) := by
  rw [Finset.mem_filter]
  exact fun h => lt_irrefl _ h.2

/-- `Σ_{j<m} D_j/β_j` is the second component of `betaAux`. -/
lemma betaAux_snd_eq (c : Consts) : ∀ m : ℕ, m ≤ hh n + 1 →
    (betaAux c n m).2 = ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m),
      DD c n j / beta c n j := by
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : Finset.univ.filter (fun j : Lvl n => (j : ℕ) < 0) = ∅ := by
      ext j
      simp
    rw [h0, Finset.sum_empty]
    rfl
  | succ m ih =>
    intro hm
    have hm' : m < hh n + 1 := hm
    have e := filter_lt_succ (⟨m, hm'⟩ : Lvl n)
    have hni := notMem_filter_lt (⟨m, hm'⟩ : Lvl n)
    have e' : Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m + 1) =
        insert (⟨m, hm'⟩ : Lvl n) (Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m)) := e
    rw [e', Finset.sum_insert hni, ← ih (Nat.le_of_lt hm'), betaAux_succ_snd, add_comm]
    rfl

/-- `Σ_{j<k} D_j/β_j ≤ λ/β_k`. -/
lemma sum_gate_param_le (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (k : Lvl n) :
    ∑ j ∈ Finset.univ.filter (fun j : Lvl n => j < k), DD c n j / beta c n j ≤
      lamN c n / beta c n k := by
  have hl := lamN_pos c hlam n
  have hθ0 : 0 < c.eta * lamN c n := mul_pos hη hl
  have hD : ∀ j, 0 < DD c n j := fun j => (DD_le c hCg n j).1
  have hfil : Finset.univ.filter (fun j : Lvl n => j < k) =
      Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (k : ℕ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.lt_def
  rw [hfil, ← betaAux_snd_eq c (k : ℕ) (Nat.le_of_lt k.2)]
  have hβ := Gate.beta_pos c hCg hη hlam n k
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (k : ℕ) := ⟨_, rfl⟩
  rw [← hm] at hβ ⊢
  cases m with
  | zero =>
    have e : (betaAux c n 0).2 = 0 := rfl
    rw [e]
    exact div_nonneg hl.le hβ.le
  | succ m =>
    have hs := betaAux_snd_pos c n hθ0 hD m
    have e : beta c n (m + 1) = c.eta * lamN c n * ((betaAux c n (m + 1)).2)⁻¹ := rfl
    rw [e, le_div_iff₀ (mul_pos hθ0 (inv_pos.2 hs))]
    have h1 : (betaAux c n (m + 1)).2 * (c.eta * lamN c n * ((betaAux c n (m + 1)).2)⁻¹) =
        c.eta * lamN c n := by
      field_simp
    rw [h1]
    have h2 : c.eta * lamN c n ≤ 1 * lamN c n := mul_le_mul_of_nonneg_right hη1 hl.le
    linarith

/-! ## The degrees -/

lemma sum_inv_sq_Icc (N : ℕ) : ∑ q ∈ Finset.Icc 2 (N + 1), 1 / (q : ℝ) ^ 2 ≤ 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Finset.Icc 2 (N + 1 + 1) = insert (N + 1 + 1) (Finset.Icc 2 (N + 1)) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : (N + 1 + 1) ∉ Finset.Icc 2 (N + 1) := by
      simp
    rw [h1, Finset.sum_insert h2]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h3 : 1 / (((N + 1 + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast at ih h3 ⊢
    linarith

/-- `Σ_{p ∈ 𝒫} p^{-2} ≤ 1`. -/
lemma sum_inv_sq_deg (n : ℕ) : ∑ p : Deg n, 1 / (p.1 : ℝ) ^ 2 ≤ 1 := by
  have h1 : ∑ p : Deg n, 1 / (p.1 : ℝ) ^ 2 = ∑ q ∈ degs n, 1 / (q : ℝ) ^ 2 :=
    Finset.sum_coe_sort (degs n) (fun q : ℕ => 1 / (q : ℝ) ^ 2)
  have hsub : degs n ⊆ Finset.Icc 2 (PP n + 1) := by
    intro q hq
    unfold degs at hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have h2 : ∑ q ∈ degs n, 1 / (q : ℝ) ^ 2 ≤ ∑ q ∈ Finset.Icc 2 (PP n + 1), 1 / (q : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => div_nonneg zero_le_one (sq_nonneg _)
  have h3 := sum_inv_sq_Icc (PP n)
  have h4 : (0 : ℝ) ≤ 1 / ((PP n : ℝ) + 1) :=
    div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  rw [h1]
  linarith

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Mass.Good ====================

section

/-!
# The weight on the good event (Fact 9 and the second part of Lemma 6.2)

Zhou, Suzuki, arXiv:2611.05813, §6.1 (Definition 6.1, Fact 9, (49), (51)) and the proof of
`E Z_good ≥ (1 − η_n) M` in §6.2 (pp. 49–52).

* `tiltVec c x = Σ_i β_i Φ_i(x)`, so that `Σ_i β_i H_i^Ξ(x) = ⟨Ξ, tiltVec c x⟩` and
  `m(x) = exp(‖tiltVec c x‖² / 2)`, with `‖tiltVec c x‖² ≤ n Σ_i β_i² v_i` and equality on the
  shell `R`.
* On the good event every gate equals one and every truncation is inactive, so
  `w(Ξ, x) = exp(−⟨Ξ, tiltVec c x⟩)` (Fact 9).
* For `x ∈ R`, completing the square moves the windows of the good event to the origin:
  `E[w 1_F] = m_* P(|H_{i,p}| ≤ eps_g β_i n a_{i,p}² / 4 for all (i, p))`, and the Gaussian tail and a
  union bound give (54).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev.Mass

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gauss
  SampQueryLB.Dev.Prop42 OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## The amplitudes -/

lemma aa_pos₀ (n : ℕ) (i : Lvl n) (p : Deg n) : 0 < aa n i p := by
  have hQ : (0 : ℝ) < (QQ n : ℝ) := by exact_mod_cast QQ_pos n
  exact lt_of_lt_of_le (by positivity) (aa_ge n i p)

lemma aa_le_inv (n : ℕ) (i : Lvl n) (p : Deg n) : aa n i p ≤ 1 / (p.1 : ℝ) := by
  have hp4 : (4 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (four_le_deg p)
  have hS : (1 : ℝ) ≤ (S n i : ℝ) := by exact_mod_cast S_pos n i
  have hb : (1 : ℝ) ≤ ((hh n - i + 1 : ℕ) : ℝ) := by
    have h : 1 ≤ hh n - i + 1 := by omega
    exact_mod_cast h
  have hP : (7 : ℝ) ≤ (PP n : ℝ) := by
    have hQ := QQ_two_le n
    rw [PP_cast]
    calc (7 : ℝ) ≤ 2 ^ 64 := by norm_num
      _ ≤ (QQ n : ℝ) ^ 64 := pow_le_pow_left₀ (by norm_num) hQ 64
  have hl : 1 ≤ Real.log (2 * (PP n : ℝ) * S n i) := by
    have h1 : (7 : ℝ) * 1 ≤ (PP n : ℝ) * S n i := mul_le_mul hP hS (by norm_num) (by linarith)
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    linarith
  have hsq : 1 ≤ Real.sqrt (((hh n - i + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)) := by
    rw [Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le hb hl
  have h1 : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 4 := by
    calc (p.1 : ℝ) = (p.1 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p.1 : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (1 : ℝ) ≤ (S n i : ℝ) ^ 2 := one_le_pow₀ hS
  unfold aa
  refine one_div_le_one_div_of_le (by linarith) ?_
  calc (p.1 : ℝ) = (p.1 : ℝ) * 1 * 1 := by ring
    _ ≤ (p.1 : ℝ) ^ 4 * (S n i : ℝ) ^ 2 *
        Real.sqrt (((hh n - i + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)) :=
      mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) hsq (by norm_num)
        (by positivity)

/-- `v_i = Σ_p a_{i,p}² ≤ 1`. -/
lemma sum_aa_sq_le (n : ℕ) (i : Lvl n) : ∑ p : Deg n, aa n i p ^ 2 ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (sum_inv_sq_deg n)
  have h0 := (aa_pos₀ n i p).le
  have h1 := aa_le_inv n i p
  calc aa n i p ^ 2 ≤ (1 / (p.1 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 1 / (p.1 : ℝ) ^ 2 := by rw [div_pow, one_pow]

/-! ## The shell -/

lemma shell_ratio (hn : 0 < n) {x : Point (dn n)} (hx : x ∈ shell n) (j : Lvl n) :
    0.75 ≤ ‖blk x j‖ / Real.sqrt n ∧ ‖blk x j‖ / Real.sqrt n ≤ 0.9 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  obtain ⟨h1, h2⟩ := hx j
  exact ⟨(le_div_iff₀ hs).2 h1, (div_le_iff₀ hs).2 h2⟩

lemma blk_ne_zero_of_shell (hn : 0 < n) {x : Point (dn n)} (hx : x ∈ shell n) (j : Lvl n) :
    blk x j ≠ 0 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 := (hx j).1
  intro h0
  rw [h0, norm_zero] at h1
  have : (0 : ℝ) < 0.75 * Real.sqrt n := by positivity
  linarith

/-- `J = 1` on `[0.75, 0.9]`. -/
lemma Jcut_eq_one {r : ℝ} (h1 : 0.75 ≤ r) (h2 : r ≤ 0.9) : Jcut r = 1 := by
  rw [Jcut_eq, G2_eq_one (a := r - 0.725) (b := 0.75 - r) (by linarith) (by linarith),
    G2_eq_one (a := 0.925 - r) (b := r - 0.9) (by linarith) (by linarith), mul_one]

lemma Ccut_eq_one_of_shell (hn : 0 < n) {x : Point (dn n)} (hx : x ∈ shell n) (i : Lvl n) :
    Ccut i x = 1 := by
  unfold Ccut
  exact Finset.prod_eq_one fun j _ =>
    chiCut_eq_one (by linarith [(shell_ratio hn hx j).1]) (by linarith [(shell_ratio hn hx j).2])

lemma Ccut_sq_le_one (i : Lvl n) (x : Point (dn n)) : Ccut i x ^ 2 ≤ 1 := by
  have h0 := Ccut_nonneg i x
  have h1 : Ccut i x ≤ 1 := by
    unfold Ccut
    exact Finset.prod_le_one (fun _ _ => chiCut_nonneg _) fun _ _ => chiCut_le_one _
  exact pow_le_one₀ h0 h1

lemma norm_pureT_vfield_le (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    ‖pureT (vfield j p x)‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (norm_pureT_le_one fun _ => sum_uvec_sq_le x _)

lemma norm_pureT_vfield_of_shell (hn : 0 < n) {x : Point (dn n)} (hx : x ∈ shell n) (j : Lvl n)
    (p : Deg n) : ‖pureT (vfield j p x)‖ = 1 :=
  norm_pureT fun _ =>
    uvec_isUnitVec x (Nat.lt_succ_of_le (lvl_le j p _)) (blk_ne_zero_of_shell hn hx _)

/-! ## The tilt vector -/

/-- `Σ_i β_i Φ_i(x)`. -/
noncomputable def tiltVec (c : Consts) (x : Point (dn n)) : Coef n :=
  ∑ i : Lvl n, beta c n i • featLevel i x

lemma inner_tiltVec (c : Consts) (Ξ : Coef n) (x : Point (dn n)) :
    ⟪Ξ, tiltVec c x⟫ = ∑ i : Lvl n, beta c n i * field Ξ i x := by
  unfold tiltVec field
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _

/-- `m(x) = exp(‖Σ_i β_i Φ_i(x)‖² / 2)` (51). -/
lemma mtilt_eq (c : Consts) (x : Point (dn n)) :
    mtilt c n x = ENNReal.ofReal (Real.exp (‖tiltVec c x‖ ^ 2 / 2)) := by
  unfold mtilt mu
  simp only [← inner_tiltVec]
  exact lintegral_exp_neg_inner (tiltVec c x)

lemma blockProj_tiltVec (c : Consts) (x : Point (dn n)) (j : Lvl n) (q : Deg n) :
    blockProj j q (tiltVec c x) =
      (beta c n j * (Real.sqrt n * aa n j q * Ccut j x)) • pureT (vfield j q x) := by
  unfold tiltVec featLevel
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_smul, map_sum, Finset.sum_eq_single q]
    · rw [blockProj_feat_self, smul_smul]
    · intro p _ hp
      exact blockProj_feat_ne (fun e => hp (Prod.ext_iff.1 e).2.symm) x
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    rw [map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro p _
    exact blockProj_feat_ne (fun e => hi (Prod.ext_iff.1 e).1.symm) x
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `n Σ_i β_i² v_i`, twice the exponent of `m_*`. -/
noncomputable def msq (c : Consts) (n : ℕ) : ℝ :=
  ∑ b : Lvl n × Deg n, beta c n b.1 ^ 2 * ((n : ℝ) * aa n b.1 b.2 ^ 2)

lemma norm_tiltVec_sq (c : Consts) (x : Point (dn n)) :
    ‖tiltVec c x‖ ^ 2 = ∑ b : Lvl n × Deg n, beta c n b.1 ^ 2 * ((n : ℝ) * aa n b.1 b.2 ^ 2) *
      (Ccut b.1 x ^ 2 * ‖pureT (vfield b.1 b.2 x)‖ ^ 2) := by
  rw [norm_sq_eq_sum_blocks]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have e : (beta c n b.1 * (Real.sqrt n * aa n b.1 b.2 * Ccut b.1 x)) ^ 2 =
      beta c n b.1 ^ 2 * (Real.sqrt n * Real.sqrt n * aa n b.1 b.2 ^ 2) * Ccut b.1 x ^ 2 := by
    ring
  rw [blockProj_tiltVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, e, hn]
  ring

lemma norm_tiltVec_sq_le (c : Consts) (x : Point (dn n)) : ‖tiltVec c x‖ ^ 2 ≤ msq c n := by
  rw [norm_tiltVec_sq]
  unfold msq
  refine Finset.sum_le_sum fun b _ => ?_
  have h0 : 0 ≤ beta c n b.1 ^ 2 * ((n : ℝ) * aa n b.1 b.2 ^ 2) := by positivity
  have h1 : Ccut b.1 x ^ 2 * ‖pureT (vfield b.1 b.2 x)‖ ^ 2 ≤ 1 :=
    mul_le_one₀ (Ccut_sq_le_one b.1 x) (by positivity) (norm_pureT_vfield_le b.1 b.2 x)
  exact mul_le_of_le_one_right h0 h1

lemma norm_tiltVec_sq_of_shell (c : Consts) (hn : 0 < n) {x : Point (dn n)} (hx : x ∈ shell n) :
    ‖tiltVec c x‖ ^ 2 = msq c n := by
  rw [norm_tiltVec_sq]
  unfold msq
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Ccut_eq_one_of_shell hn hx, norm_pureT_vfield_of_shell hn hx, one_pow, mul_one, mul_one]

/-- `m(x) ≤ m_*`. -/
lemma mtilt_le (c : Consts) (x : Point (dn n)) :
    mtilt c n x ≤ ENNReal.ofReal (Real.exp (msq c n / 2)) := by
  rw [mtilt_eq]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  linarith [norm_tiltVec_sq_le c x]

lemma fieldp_tiltVec_of_shell (c : Consts) (hn : 0 < n) {x : Point (dn n)} (hx : x ∈ shell n)
    (i : Lvl n) (p : Deg n) :
    fieldp (tiltVec c x) i p x = beta c n i * ((n : ℝ) * aa n i p ^ 2) := by
  unfold fieldp
  rw [inner_eq_sum_blocks, Finset.sum_eq_single (i, p)]
  · have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [blockProj_tiltVec, blockProj_feat_self, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, Ccut_eq_one_of_shell hn hx, norm_pureT_vfield_of_shell hn hx]
    calc beta c n i * (Real.sqrt n * aa n i p * 1) * (Real.sqrt n * aa n i p * 1 * 1 ^ 2)
        = beta c n i * (Real.sqrt n * Real.sqrt n * aa n i p ^ 2) := by ring
      _ = _ := by rw [hsq]
  · intro b _ hb
    rw [blockProj_feat_ne (j' := b.1) (p' := b.2) hb, inner_zero_right]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## Fact 9 -/

lemma abs_field_le_of_good (c : Consts) (hn : 0 < n) {i : Lvl n} (hβ : 0 < beta c n i)
    {Ξ : Coef n} {x : Point (dn n)}
    (he : ∀ p : Deg n, |energy Ξ i p x + beta c n i| ≤ epsG * beta c n i / 4) :
    |field Ξ i x| ≤ 2 * ((n : ℝ) * beta c n i) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : ∀ p : Deg n, |fieldp Ξ i p x| ≤ 2 * ((n : ℝ) * beta c n i) * aa n i p ^ 2 := by
    intro p
    have ha := aa_pos₀ n i p
    have hden : 0 < (n : ℝ) * aa n i p ^ 2 := by positivity
    have h1 : fieldp Ξ i p x = energy Ξ i p x * ((n : ℝ) * aa n i p ^ 2) := by
      unfold energy
      rw [div_mul_cancel₀ _ hden.ne']
    have h2 : |energy Ξ i p x| ≤ 2 * beta c n i := by
      have h3 := he p
      have hε : epsG = 1 / 100 := rfl
      rw [hε] at h3
      rw [abs_le] at h3 ⊢
      constructor <;> linarith [h3.1, h3.2]
    rw [h1, abs_mul, abs_of_pos hden]
    calc |energy Ξ i p x| * ((n : ℝ) * aa n i p ^ 2)
        ≤ 2 * beta c n i * ((n : ℝ) * aa n i p ^ 2) := mul_le_mul_of_nonneg_right h2 hden.le
      _ = 2 * ((n : ℝ) * beta c n i) * aa n i p ^ 2 := by ring
  rw [field_eq_sum]
  calc |∑ p : Deg n, fieldp Ξ i p x| ≤ ∑ p : Deg n, |fieldp Ξ i p x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Deg n, 2 * ((n : ℝ) * beta c n i) * aa n i p ^ 2 :=
        Finset.sum_le_sum fun p _ => hp p
    _ = 2 * ((n : ℝ) * beta c n i) * ∑ p : Deg n, aa n i p ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 2 * ((n : ℝ) * beta c n i) * 1 :=
        mul_le_mul_of_nonneg_left (sum_aa_sq_le n i) (by positivity)
    _ = 2 * ((n : ℝ) * beta c n i) := mul_one _

/-- **Fact 9.** On the good event, `w(Ξ, x) = exp(−Σ_i β_i H_i^Ξ(x))`. -/
theorem wt_eq_of_good (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i) (hlam : 0 < lamN c n)
    (hlam1 : lamN c n ≤ 1 / 2) {Ξ : Coef n} {x : Point (dn n)} (hx : x ∈ shell n)
    (he : ∀ (i : Lvl n) (p : Deg n), |energy Ξ i p x + beta c n i| ≤ epsG * beta c n i / 4) :
    wt c Ξ x = Real.exp (-⟪Ξ, tiltVec c x⟫) := by
  have hgate : ∀ i : Lvl n, gate c Ξ i x = 1 := fun i =>
    gate_eq_one_of c (hβ i)
      (fun j _ => Jcut_eq_one (shell_ratio hn hx j).1 (shell_ratio hn hx j).2)
      (fun p => by
        have := he i p
        linarith)
  have hprod : ∀ i : Lvl n, gateProd c Ξ i x = 1 := fun i =>
    Finset.prod_eq_one fun j _ => hgate j
  have hU : ∀ i : Lvl n, Ucut c n i (field Ξ i x) = beta c n i * field Ξ i x := fun i => by
    refine Ucut_eq_of_abs_le c hn (hβ i) hlam ?_
    have h1 := abs_field_le_of_good c hn (hβ i) (he i)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : 0 ≤ (n : ℝ) * beta c n i := (mul_pos hn0 (hβ i)).le
    calc lamN c n * |field Ξ i x| ≤ 1 / 2 * (2 * ((n : ℝ) * beta c n i)) :=
          mul_le_mul hlam1 h1 (abs_nonneg _) (by norm_num)
      _ = (n : ℝ) * beta c n i := by ring
  have hsum : ∑ i : Lvl n, gateProd c Ξ i x * Ucut c n i (field Ξ i x) =
      ∑ i : Lvl n, beta c n i * field Ξ i x :=
    Finset.sum_congr rfl fun i _ => by rw [hprod, hU, one_mul]
  unfold wt
  rw [inner_tiltVec, hsum]

/-! ## The lower bound on the shell -/

lemma continuous_energy_left (i : Lvl n) (p : Deg n) (x : Point (dn n)) :
    Continuous fun Ξ : Coef n => energy Ξ i p x := by
  have h : (fun Ξ : Coef n => energy Ξ i p x) =
      fun Ξ : Coef n => ⟪Ξ, feat i p x⟫ / ((n : ℝ) * aa n i p ^ 2) := rfl
  rw [h]
  exact (continuous_id.inner continuous_const).div_const _

/-- The section of the good event at a point of the shell. -/
noncomputable def goodSec (c : Consts) (x : Point (dn n)) : Set (Coef n) :=
  {Ξ | ∀ (i : Lvl n) (p : Deg n), |energy Ξ i p x + beta c n i| ≤ epsG * beta c n i / 4}

lemma measurableSet_goodSec (c : Consts) (x : Point (dn n)) : MeasurableSet (goodSec c x) := by
  have h : goodSec c x = Set.iInter fun i : Lvl n => Set.iInter fun p : Deg n =>
      {Ξ : Coef n | |energy Ξ i p x + beta c n i| ≤ epsG * beta c n i / 4} := by
    ext Ξ
    simp only [goodSec, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun p =>
    (isClosed_le (continuous_abs.comp ((continuous_energy_left i p x).add continuous_const))
      continuous_const).measurableSet

/-- The tail term of the pair `(i, p)` in (54). -/
noncomputable def tailTerm (c : Consts) (n : ℕ) (b : Lvl n × Deg n) : ℝ :=
  2 * Real.exp (-(epsG ^ 2 * beta c n b.1 ^ 2 * ((n : ℝ) * aa n b.1 b.2 ^ 2) / 32))

/-- After the translation by the tilt vector, the windows of the good event are centred. -/
lemma shifted_goodSec_compl_subset (c : Consts) (hn : 0 < n) {x : Point (dn n)}
    (hx : x ∈ shell n) :
    {Ξ : Coef n | Ξ - tiltVec c x ∈ goodSec c x}ᶜ ⊆
      Set.iUnion fun b : Lvl n × Deg n =>
        {Ξ : Coef n | epsG * beta c n b.1 * ((n : ℝ) * aa n b.1 b.2 ^ 2) / 4 ≤
          |⟪Ξ, feat b.1 b.2 x⟫|} := by
  intro Ξ hΞ
  by_contra hcon
  refine hΞ ?_
  have hall : ∀ (i : Lvl n) (p : Deg n),
      |⟪Ξ, feat i p x⟫| < epsG * beta c n i * ((n : ℝ) * aa n i p ^ 2) / 4 := by
    intro i p
    by_contra hlt
    exact hcon (Set.mem_iUnion.2 ⟨(i, p), not_lt.1 hlt⟩)
  intro i p
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := aa_pos₀ n i p
  have hden : 0 < (n : ℝ) * aa n i p ^ 2 := by positivity
  have h1 : energy (Ξ - tiltVec c x) i p x + beta c n i =
      ⟪Ξ, feat i p x⟫ / ((n : ℝ) * aa n i p ^ 2) := by
    have h2 : fieldp (Ξ - tiltVec c x) i p x =
        ⟪Ξ, feat i p x⟫ - beta c n i * ((n : ℝ) * aa n i p ^ 2) := by
      rw [← fieldp_tiltVec_of_shell c hn hx i p]
      unfold fieldp
      rw [inner_sub_left]
    unfold energy
    rw [h2, sub_div, mul_div_assoc, div_self hden.ne', mul_one]
    ring
  rw [h1, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have h3 := (hall i p).le
  calc |⟪Ξ, feat i p x⟫| ≤ epsG * beta c n i * ((n : ℝ) * aa n i p ^ 2) / 4 := h3
    _ = epsG * beta c n i / 4 * ((n : ℝ) * aa n i p ^ 2) := by ring

lemma tail_pair_le (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i) {x : Point (dn n)}
    (hx : x ∈ shell n) (b : Lvl n × Deg n) :
    mu n {Ξ : Coef n | epsG * beta c n b.1 * ((n : ℝ) * aa n b.1 b.2 ^ 2) / 4 ≤
        |⟪Ξ, feat b.1 b.2 x⟫|} ≤ ENNReal.ofReal (tailTerm c n b) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := aa_pos₀ n b.1 b.2
  have hε : (0 : ℝ) < epsG := by unfold epsG; norm_num
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hB : ‖feat b.1 b.2 x‖ ≤ Real.sqrt n * aa n b.1 b.2 := by
    have h := norm_feat_le b.1 b.2 x
    rw [abs_of_pos ha, Ccut_eq_one_of_shell hn hx, abs_one, mul_one] at h
    exact h
  have hs : 0 < epsG * beta c n b.1 * ((n : ℝ) * aa n b.1 b.2 ^ 2) / 4 := by
    have := hβ b.1
    positivity
  have h := std_abs_inner_ge_le (E := Coef n) (feat b.1 b.2 x) hB hs
  have hexp : -(epsG * beta c n b.1 * ((n : ℝ) * aa n b.1 b.2 ^ 2) / 4) ^ 2 /
      (2 * (Real.sqrt n * aa n b.1 b.2) ^ 2) =
      -(epsG ^ 2 * beta c n b.1 ^ 2 * ((n : ℝ) * aa n b.1 b.2 ^ 2) / 32) := by
    rw [mul_pow, hss]
    field_simp
    ring
  rw [hexp] at h
  exact h

/-- **(54).** For `x` in the shell,
`E[w 1_F] ≥ m_* (1 − Σ_{i,p} 2 exp(−eps_g² β_i² n a_{i,p}² / 32))`. -/
theorem lintegral_good_ge (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i)
    (hlam : 0 < lamN c n) (hlam1 : lamN c n ≤ 1 / 2) {x : Point (dn n)} (hx : x ∈ shell n) :
    ENNReal.ofReal (Real.exp (msq c n / 2)) *
        (1 - ∑ b : Lvl n × Deg n, ENNReal.ofReal (tailTerm c n b)) ≤
      ∫⁻ Ξ, {Ξ : Coef n | (Ξ, x) ∈ goodEv c n}.indicator
        (fun Ξ => ENNReal.ofReal (wt c Ξ x)) Ξ ∂mu n := by
  have hsec : {Ξ : Coef n | (Ξ, x) ∈ goodEv c n} = goodSec c x := by
    ext Ξ
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have hind : ∀ Ξ : Coef n, (goodSec c x).indicator (fun Ξ => ENNReal.ofReal (wt c Ξ x)) Ξ =
      (goodSec c x).indicator
        (fun Ξ => ENNReal.ofReal (Real.exp (-⟪Ξ, tiltVec c x⟫))) Ξ := fun Ξ => by
    by_cases hΞ : Ξ ∈ goodSec c x
    · rw [Set.indicator_of_mem hΞ, Set.indicator_of_mem hΞ,
        wt_eq_of_good c hn hβ hlam hlam1 hx hΞ]
    · rw [Set.indicator_of_notMem hΞ, Set.indicator_of_notMem hΞ]
  have hmeasU : ∀ b : Lvl n × Deg n, MeasurableSet
      {Ξ : Coef n | epsG * beta c n b.1 * ((n : ℝ) * aa n b.1 b.2 ^ 2) / 4 ≤
        |⟪Ξ, feat b.1 b.2 x⟫|} := fun b =>
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_id.inner continuous_const))).measurableSet
  have hprob : (1 : ℝ≥0∞) - ∑ b : Lvl n × Deg n, ENNReal.ofReal (tailTerm c n b) ≤
      mu n {Ξ : Coef n | Ξ - tiltVec c x ∈ goodSec c x} := by
    have hP : IsProbabilityMeasure (mu n) := by
      unfold mu
      infer_instance
    have hU : mu n (Set.iUnion fun b : Lvl n × Deg n =>
        {Ξ : Coef n | epsG * beta c n b.1 * ((n : ℝ) * aa n b.1 b.2 ^ 2) / 4 ≤
          |⟪Ξ, feat b.1 b.2 x⟫|}) ≤ ∑ b : Lvl n × Deg n, ENNReal.ofReal (tailTerm c n b) :=
      (measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun b _ => tail_pair_le c hn hβ hx b)
    have hc : mu n {Ξ : Coef n | Ξ - tiltVec c x ∈ goodSec c x}ᶜ ≤
        ∑ b : Lvl n × Deg n, ENNReal.ofReal (tailTerm c n b) :=
      (measure_mono (shifted_goodSec_compl_subset c hn hx)).trans hU
    have hset : MeasurableSet {Ξ : Coef n | Ξ - tiltVec c x ∈ goodSec c x} :=
      (measurable_id.sub_const (tiltVec c x)) (measurableSet_goodSec c x)
    have h1 := prob_compl_eq_one_sub (μ := mu n) hset
    have h2 : mu n {Ξ : Coef n | Ξ - tiltVec c x ∈ goodSec c x} =
        1 - mu n {Ξ : Coef n | Ξ - tiltVec c x ∈ goodSec c x}ᶜ := by
      rw [h1, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [h2]
    exact tsub_le_tsub_left hc 1
  rw [hsec]
  simp only [hind]
  have hCM := lintegral_exp_inner_indicator (E := Coef n) (tiltVec c x)
    (measurableSet_goodSec c x)
  have hmu : mu n = stdGaussian (Coef n) := rfl
  rw [hmu, hCM, norm_tiltVec_sq_of_shell c hn hx]
  rw [hmu] at hprob
  exact mul_le_mul_right hprob _

end SampQueryLB.Dev.Mass

end

-- ==================== P2M.SampQueryLB.Mass.Meas ====================

section

/-!
# The masses of §6.1: measurability and elementary bounds

Zhou, Suzuki, arXiv:2611.05813, §6.1 (pp. 49–50). The weight `w(Ξ, x)` and the linear weight
`exp(−Σ_i β_i H_i^Ξ(x))` are continuous in `(Ξ, x)`, the shell and the good event are closed,
`Z = Z_good + Z_bad`, and `m_* γ_n(R) ≤ M ≤ m_*`, `M ≥ 1`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Tensor SampQueryLB.Dev.Mass
  OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Measurability -/

lemma continuous_wt_joint (c : Consts) :
    Continuous fun z : Coef n × Point (dn n) => wt c z.1 z.2 := by
  have h : Continuous fun z : Coef n × Point (dn n) =>
      ∑ i : Lvl n, gateProd c z.1 i z.2 * Ucut c n i (field z.1 i z.2) :=
    continuous_finset_sum _ fun i _ =>
      (contDiff_gateProd_joint c i).continuous.mul
        ((contDiff_Ucut c n i).continuous.comp (contDiff_field_joint i).continuous)
  exact Real.continuous_exp.comp h.neg

lemma measurable_wt_joint (c : Consts) :
    Measurable fun z : Coef n × Point (dn n) => ENNReal.ofReal (wt c z.1 z.2) :=
  (continuous_wt_joint c).measurable.ennreal_ofReal

lemma measurableSet_shell (n : ℕ) : MeasurableSet (shell n) := by
  have h : shell n = Set.iInter fun j : Lvl n =>
      {x : Point (dn n) | 0.75 * Real.sqrt n ≤ ‖blk x j‖ ∧ ‖blk x j‖ ≤ 0.9 * Real.sqrt n} := by
    ext x
    simp only [shell, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  refine MeasurableSet.iInter fun j => ?_
  have hc : Continuous fun x : Point (dn n) => ‖blk x j‖ := (contDiff_blk j).continuous.norm
  exact ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).measurableSet

lemma measurableSet_goodEv (c : Consts) (n : ℕ) : MeasurableSet (goodEv c n) := by
  have h : goodEv c n = (Prod.snd ⁻¹' shell n) ∩
      Set.iInter fun i : Lvl n => Set.iInter fun p : Deg n =>
        {z : Coef n × Point (dn n) |
          |energy z.1 i p z.2 + beta c n i| ≤ epsG * beta c n i / 4} := by
    ext z
    simp only [goodEv, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
  rw [h]
  refine (measurable_snd (measurableSet_shell n)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun p => ?_)
  exact (isClosed_le
    (continuous_abs.comp ((contDiff_energy_joint i p).continuous.add continuous_const))
    continuous_const).measurableSet

/-- The integrand of `Z_good`, as a function of the pair. -/
noncomputable def goodW (c : Consts) (z : Coef n × Point (dn n)) : ℝ≥0∞ :=
  (goodEv c n).indicator (fun z => ENNReal.ofReal (wt c z.1 z.2)) z

lemma measurable_goodW (c : Consts) : Measurable (goodW (n := n) c) :=
  (measurable_wt_joint c).indicator (measurableSet_goodEv c n)

lemma goodW_eq (c : Consts) (Ξ : Coef n) (x : Point (dn n)) :
    goodW c (Ξ, x) =
      {x | (Ξ, x) ∈ goodEv c n}.indicator (fun x => ENNReal.ofReal (wt c Ξ x)) x := by
  unfold goodW
  by_cases h : (Ξ, x) ∈ goodEv c n
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ {x | (Ξ, x) ∈ goodEv c n} from h)]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show x ∉ {x | (Ξ, x) ∈ goodEv c n} from h)]

lemma goodW_eq' (c : Consts) (Ξ : Coef n) (x : Point (dn n)) :
    goodW c (Ξ, x) =
      {Ξ : Coef n | (Ξ, x) ∈ goodEv c n}.indicator (fun Ξ => ENNReal.ofReal (wt c Ξ x)) Ξ := by
  unfold goodW
  by_cases h : (Ξ, x) ∈ goodEv c n
  · rw [Set.indicator_of_mem h,
      Set.indicator_of_mem (show Ξ ∈ {Ξ : Coef n | (Ξ, x) ∈ goodEv c n} from h)]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show Ξ ∉ {Ξ : Coef n | (Ξ, x) ∈ goodEv c n} from h)]

/-! ## The coefficient law -/

lemma isProbabilityMeasure_mu (n : ℕ) : IsProbabilityMeasure (mu n) := by
  unfold mu
  infer_instance

/-! ## The masses -/

/-- `M ≤ m_*`. -/
lemma Mmass_le (c : Consts) (n : ℕ) : Mmass c n ≤ ENNReal.ofReal (Real.exp (msq c n / 2)) := by
  have := isProbabilityMeasure_gammaN n
  unfold Mmass
  calc ∫⁻ x, mtilt c n x ∂gammaN n
      ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp (msq c n / 2)) ∂gammaN n :=
        lintegral_mono fun x => mtilt_le c x
    _ = ENNReal.ofReal (Real.exp (msq c n / 2)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- `M ≥ 1`. -/
lemma one_le_Mmass (c : Consts) (n : ℕ) : 1 ≤ Mmass c n := by
  have := isProbabilityMeasure_gammaN n
  have hone : ∫⁻ _x, (1 : ℝ≥0∞) ∂gammaN n = 1 := by
    rw [lintegral_const, measure_univ, mul_one]
  unfold Mmass
  rw [← hone]
  refine lintegral_mono fun x => ?_
  rw [mtilt_eq, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

lemma measurable_Zgood (c : Consts) : Measurable fun Ξ : Coef n => Zgood c Ξ := by
  have := isProbabilityMeasure_gammaN n
  have h : (fun Ξ : Coef n => Zgood c Ξ) = fun Ξ => ∫⁻ x, goodW c (Ξ, x) ∂gammaN n := by
    funext Ξ
    unfold Zgood
    simp only [goodW_eq]
  rw [h]
  have h2 := (measurable_goodW (n := n) c).lintegral_prod_right' (ν := gammaN n)
  exact h2

/-- `Z = Z_good + Z_bad`. -/
lemma Zmass_eq_add (c : Consts) (Ξ : Coef n) : Zmass c Ξ = Zgood c Ξ + Zbad c Ξ := by
  have hsec : MeasurableSet {x : Point (dn n) | (Ξ, x) ∈ goodEv c n} :=
    measurable_prodMk_left (measurableSet_goodEv c n)
  have hWm : Measurable fun x : Point (dn n) => ENNReal.ofReal (wt c Ξ x) := by
    have h := (measurable_wt_joint (n := n) c).comp
      (measurable_prodMk_left (x := Ξ) (β := Point (dn n)))
    exact h
  have hadd := lintegral_add_left (μ := gammaN n) (hWm.indicator hsec)
    ({x : Point (dn n) | (Ξ, x) ∉ goodEv c n}.indicator fun x => ENNReal.ofReal (wt c Ξ x))
  unfold Zmass Zgood Zbad
  rw [← hadd]
  refine lintegral_congr fun x => ?_
  exact (Set.indicator_self_add_compl_apply {x : Point (dn n) | (Ξ, x) ∈ goodEv c n}
    (fun x => ENNReal.ofReal (wt c Ξ x)) x).symm

/-! ## The mass `M` from below -/

lemma Mmass_ge (c : Consts) (hn : 0 < n) :
    ENNReal.ofReal (Real.exp (msq c n / 2)) *
        (1 - ENNReal.ofReal (2 * ((hh n : ℝ) + 1) * Real.exp (-(n : ℝ) / 1000))) ≤
      Mmass c n := by
  have := isProbabilityMeasure_gammaN n
  have hsh := measurableSet_shell n
  have hshell : 1 - ENNReal.ofReal (2 * ((hh n : ℝ) + 1) * Real.exp (-(n : ℝ) / 1000)) ≤
      gammaN n (shell n) := by
    have h2 := prob_compl_eq_one_sub (μ := gammaN n) hsh
    have h3 : gammaN n (shell n) = 1 - gammaN n (shell n)ᶜ := by
      rw [h2, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [h3]
    exact tsub_le_tsub_left (gammaN_shell_compl_le n) 1
  unfold Mmass
  calc ENNReal.ofReal (Real.exp (msq c n / 2)) *
        (1 - ENNReal.ofReal (2 * ((hh n : ℝ) + 1) * Real.exp (-(n : ℝ) / 1000)))
      ≤ ENNReal.ofReal (Real.exp (msq c n / 2)) * gammaN n (shell n) :=
        mul_le_mul' le_rfl hshell
    _ = ∫⁻ _x in shell n, ENNReal.ofReal (Real.exp (msq c n / 2)) ∂gammaN n :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in shell n, mtilt c n x ∂gammaN n :=
        setLIntegral_mono' hsh fun x hx => by
          rw [mtilt_eq, norm_tiltVec_sq_of_shell c hn hx]
    _ ≤ ∫⁻ x, mtilt c n x ∂gammaN n := setLIntegral_le_lintegral _ _

/-! ## The linear weight -/

/-- `exp(−Σ_i β_i H_i^Ξ(x))`. -/
noncomputable def linW (c : Consts) (z : Coef n × Point (dn n)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-∑ i : Lvl n, beta c n i * field z.1 i z.2))

lemma measurable_linW (c : Consts) : Measurable (linW (n := n) c) := by
  have h : Continuous fun z : Coef n × Point (dn n) =>
      ∑ i : Lvl n, beta c n i * field z.1 i z.2 :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (contDiff_field_joint i).continuous
  exact (Real.continuous_exp.comp h.neg).measurable.ennreal_ofReal

lemma linW_eq (c : Consts) (Ξ : Coef n) (x : Point (dn n)) :
    linW c (Ξ, x) = ENNReal.ofReal (Real.exp (-⟪Ξ, tiltVec c x⟫)) := by
  unfold linW
  rw [inner_tiltVec]

lemma linW_mul (c : Consts) (Ξ : Coef n) (x y : Point (dn n)) :
    linW c (Ξ, x) * linW c (Ξ, y) =
      ENNReal.ofReal (Real.exp (-⟪Ξ, tiltVec c x + tiltVec c y⟫)) := by
  rw [linW_eq, linW_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inner_add_right]
  congr 2
  ring

lemma lintegral_linW_mul (c : Consts) (x y : Point (dn n)) :
    ∫⁻ Ξ, linW c (Ξ, x) * linW c (Ξ, y) ∂mu n =
      ENNReal.ofReal (Real.exp (‖tiltVec c x + tiltVec c y‖ ^ 2 / 2)) := by
  simp only [linW_mul]
  have h := lintegral_exp_neg_inner (E := Coef n) (tiltVec c x + tiltVec c y)
  exact h

lemma measurable_linW_right (c : Consts) (Ξ : Coef n) :
    Measurable fun x : Point (dn n) => linW c (Ξ, x) := by
  have h := (measurable_linW (n := n) c).comp
    (measurable_prodMk_left (x := Ξ) (β := Point (dn n)))
  exact h

/-! ## Two elementary bounds -/

lemma exp_neg_le_inv {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  have h1 := Real.add_one_le_exp t
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le ht (by linarith)

lemma exp_neg_rpow_le {N : ℝ} (hN : 16 ≤ N) :
    Real.exp (-(N ^ ((3 : ℝ) / 4))) ≤ 1 / (2 * N) := by
  have hN0 : 0 < N := by linarith
  have ht0 : 0 ≤ N ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hN0.le _
  have hq := Real.quadratic_le_exp_of_nonneg ht0
  have e1 : (N ^ ((3 : ℝ) / 4)) ^ 2 = N ^ ((3 : ℝ) / 4 * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have e2 : N ^ ((3 : ℝ) / 4 * 2) = N ^ ((1 : ℝ) + 1 / 2) := by norm_num
  have e3 : N ^ ((1 : ℝ) + 1 / 2) = N * Real.sqrt N := by
    rw [Real.rpow_add hN0, Real.rpow_one, Real.sqrt_eq_rpow]
  have h4 : 4 ≤ Real.sqrt N := (Real.le_sqrt' (by norm_num)).2 (by linarith)
  have hsq : (N ^ ((3 : ℝ) / 4)) ^ 2 = N * Real.sqrt N := by rw [e1, e2, e3]
  have hbig : 2 * N ≤ Real.exp (N ^ ((3 : ℝ) / 4)) := by
    have h5 : N * 4 ≤ N * Real.sqrt N := mul_le_mul_of_nonneg_left h4 hN0.le
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) hbig

lemma hh_add_one_le_QQ (n : ℕ) : (hh n : ℝ) + 1 ≤ (QQ n : ℝ) := by
  have h : hh n + 1 ≤ QQ n := by
    unfold QQ
    exact (Nat.lt_two_pow_self (n := hh n + 1)).le
  exact_mod_cast h

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Mass.Rot ====================

section

/-!
# Rotation invariance of `γ_n` and one-dimensional exponential moments

`γ_n` is invariant under linear isometries of `ℝ^{d_n}`, so for a unit vector `e` the functional
`⟨x, e⟩` has the law of a coordinate, and `E exp(s ⟨x, e⟩²) = √((3/4)/(3/4 − s))` for `s < 3/4`.
This is the Gaussian input of the second-moment computation of Zhou, Suzuki, arXiv:2611.05813,
§6.3 (pp. 52–53).
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev.Mass

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

lemma measurable_gibbsDensity_Bq (d : ℕ) : Measurable (gibbsDensity (Bq (d := d))) := by
  have h : Continuous fun x : Point d => Real.exp (-(3 / 4 * ‖x‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)).neg
  exact h.measurable.ennreal_ofReal

/-- Integrals against `γ` as Lebesgue integrals. -/
lemma lintegral_gibbs_Bq (d : ℕ) (F : Point d → ℝ≥0∞) :
    ∫⁻ x, F x ∂gibbs (Bq (d := d)) =
      (partition (Bq (d := d)))⁻¹ * ∫⁻ x, gibbsDensity (Bq (d := d)) x * F x := by
  unfold gibbs
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_gibbsDensity_Bq d)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  rfl

/-- `γ` is invariant under linear isometries. -/
lemma lintegral_gibbs_Bq_comp_isometry {d : ℕ} (U : Point d ≃ₗᵢ[ℝ] Point d) (F : Point d → ℝ≥0∞) :
    ∫⁻ x, F (U x) ∂gibbs (Bq (d := d)) = ∫⁻ x, F x ∂gibbs (Bq (d := d)) := by
  rw [lintegral_gibbs_Bq, lintegral_gibbs_Bq]
  congr 1
  have h := (LinearIsometryEquiv.measurePreserving U).lintegral_comp_emb
    U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x => gibbsDensity (Bq (d := d)) x * F x)
  refine Eq.trans (lintegral_congr fun x => ?_) h
  have e : gibbsDensity (Bq (d := d)) (U x) = gibbsDensity (Bq (d := d)) x := by
    unfold gibbsDensity Bq
    rw [U.norm_map]
  show gibbsDensity (Bq (d := d)) x * F (U x) = gibbsDensity (Bq (d := d)) (U x) * F (U x)
  rw [e]

/-- Gaussian integrals with coordinate weights against `γ`. -/
lemma lintegral_gibbs_Bq_weighted {d : ℕ} (cc : Fin d → ℝ) (hc : ∀ k, 0 < cc k) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (∑ k, (3 / 4 - cc k) * x k ^ 2)) ∂gibbs (Bq (d := d)) =
      ENNReal.ofReal (∏ k, Real.sqrt (3 / 4 / cc k)) := by
  have hz0 := prod_sqrt_pos d
  have hpt : ∀ x : Point d, gibbsDensity (Bq (d := d)) x *
      ENNReal.ofReal (Real.exp (∑ k, (3 / 4 - cc k) * x k ^ 2)) =
      ENNReal.ofReal (Real.exp (-∑ k, cc k * x k ^ 2)) := by
    intro x
    unfold gibbsDensity Bq
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    have h : ∀ k : Fin d, (3 / 4 - cc k) * x k ^ 2 = 3 / 4 * x k ^ 2 - cc k * x k ^ 2 :=
      fun k => by ring
    simp only [h]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    ring
  rw [lintegral_gibbs_Bq, partition_Bq]
  simp only [hpt]
  rw [lintegral_exp_neg_weighted cc hc, mul_comm, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos hz0, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hck := hc k
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

/-- The exponential moment of a squared coordinate. -/
lemma lintegral_exp_sq_coord {d : ℕ} (k : Fin d) {s : ℝ} (hs : s < 3 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (s * x k ^ 2)) ∂gibbs (Bq (d := d)) =
      ENNReal.ofReal (Real.sqrt (3 / 4 / (3 / 4 - s))) := by
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin d → ℝ, cc = fun j => if j = k then 3 / 4 - s else 3 / 4 :=
    ⟨_, rfl⟩
  have hc : ∀ j, 0 < cc j := fun j => by
    rw [hcc]
    by_cases h : j = k
    · simp only [if_pos h]
      linarith
    · simp only [if_neg h]
      norm_num
  have h1 := lintegral_gibbs_Bq_weighted cc hc
  have hsum : ∀ x : Point d, ∑ j, (3 / 4 - cc j) * x j ^ 2 = s * x k ^ 2 := by
    intro x
    rw [Finset.sum_eq_single k]
    · rw [hcc]
      simp
    · intro j _ hj
      rw [hcc]
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hprod : ∏ j, Real.sqrt (3 / 4 / cc j) = Real.sqrt (3 / 4 / (3 / 4 - s)) := by
    rw [Finset.prod_eq_single k]
    · rw [hcc]
      simp
    · intro j _ hj
      rw [hcc]
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hsum] at h1
  rw [h1, hprod]

open Submodule in
/-- **The exponential moment of a squared unit functional.** -/
theorem lintegral_exp_sq_inner {d : ℕ} (e : Point d) (he : ‖e‖ = 1) {s : ℝ} (hs : s < 3 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (s * ⟪x, e⟫ ^ 2)) ∂gibbs (Bq (d := d)) =
      ENNReal.ofReal (Real.sqrt (3 / 4 / (3 / 4 - s))) := by
  -- a coordinate exists
  have hne : e ≠ 0 := fun h => by
    rw [h, norm_zero] at he
    exact zero_ne_one he
  obtain ⟨k, _⟩ : ∃ k : Fin d, e k ≠ 0 := by
    by_contra hcon
    refine hne ?_
    ext j
    by_contra hj
    exact hcon ⟨j, hj⟩
  obtain ⟨ek, hek⟩ : ∃ ek : Point d, ek = EuclideanSpace.single k (1 : ℝ) := ⟨_, rfl⟩
  have hekn : ‖ek‖ = 1 := by
    rw [hek]
    simp
  obtain ⟨U, hU⟩ : ∃ U : Point d ≃ₗᵢ[ℝ] Point d, U e = ek :=
    ⟨reflection (Submodule.span ℝ {e - ek})ᗮ, reflection_sub (he.trans hekn.symm)⟩
  have hinner : ∀ x : Point d, ⟪x, e⟫ = (U x) k := by
    intro x
    rw [← U.inner_map_map x e, hU, hek, EuclideanSpace.inner_single_right]
    simp
  simp only [hinner]
  rw [lintegral_gibbs_Bq_comp_isometry U (fun x => ENNReal.ofReal (Real.exp (s * x k ^ 2)))]
  exact lintegral_exp_sq_coord k hs

/-- `γ` has total mass one. -/
lemma lintegral_one_gibbs_Bq (d : ℕ) : ∫⁻ _x, (1 : ℝ≥0∞) ∂gibbs (Bq (d := d)) = 1 := by
  have h := lintegral_gibbs_Bq_weighted (d := d) (fun _ => 3 / 4) (fun _ => by norm_num)
  simpa using h

/-- **The exponential moment of the square of a functional of norm at most one.** -/
theorem lintegral_exp_sq_functional_le {d : ℕ} (phi : Point d →L[ℝ] ℝ) (hphi : ‖phi‖ ≤ 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 3 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (s * phi x ^ 2)) ∂gibbs (Bq (d := d)) ≤
      ENNReal.ofReal (Real.sqrt (3 / 4 / (3 / 4 - s))) := by
  obtain ⟨e, he⟩ : ∃ e : Point d, e = (InnerProductSpace.toDual ℝ (Point d)).symm phi := ⟨_, rfl⟩
  have hphie : ∀ x : Point d, phi x = ⟪e, x⟫ := fun x => by
    rw [he, InnerProductSpace.toDual_symm_apply]
  have hen : ‖e‖ ≤ 1 := by
    rw [he, LinearIsometryEquiv.norm_map]
    exact hphi
  have hpos : (0 : ℝ) < 3 / 4 - s := by linarith
  by_cases h0 : e = 0
  · have hz : ∀ x : Point d, ENNReal.ofReal (Real.exp (s * phi x ^ 2)) = 1 := fun x => by
      rw [hphie, h0, inner_zero_left]
      simp
    simp only [hz]
    rw [lintegral_one_gibbs_Bq, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.one_le_sqrt, le_div_iff₀ hpos]
    linarith
  · have hpe : 0 < ‖e‖ := norm_pos_iff.2 h0
    obtain ⟨e0, he0⟩ : ∃ e0 : Point d, e0 = ‖e‖⁻¹ • e := ⟨_, rfl⟩
    have he0n : ‖e0‖ = 1 := by
      rw [he0, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpe.ne']
    have hee : e = ‖e‖ • e0 := by
      rw [he0, smul_smul, mul_inv_cancel₀ hpe.ne', one_smul]
    have hs' : s * ‖e‖ ^ 2 ≤ s := by
      have h1 : ‖e‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hen
      calc s * ‖e‖ ^ 2 ≤ s * 1 := mul_le_mul_of_nonneg_left h1 hs0
        _ = s := mul_one s
    have hrw : ∀ x : Point d, s * phi x ^ 2 = s * ‖e‖ ^ 2 * ⟪x, e0⟫ ^ 2 := fun x => by
      have h1 : phi x = ‖e‖ * ⟪x, e0⟫ := by
        rw [hphie]
        nth_rewrite 1 [hee]
        rw [real_inner_smul_left, real_inner_comm]
      rw [h1]
      ring
    simp only [hrw]
    rw [lintegral_exp_sq_inner e0 he0n (lt_of_le_of_lt hs' hs)]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have hpos' : (0 : ℝ) < 3 / 4 - s * ‖e‖ ^ 2 := by linarith
    rw [div_le_div_iff₀ hpos' hpos]
    nlinarith

end SampQueryLB.Dev.Mass

end

-- ==================== P2M.SampQueryLB.Mass.Target ====================

section

/-!
# The target as a weighted Gaussian

Zhou, Suzuki, arXiv:2611.05813, §6.1 (p. 49): `π^Ξ(dx) = w(Ξ, x) γ_n(dx) / Z(Ξ)`, the weight is
bounded above and below, so `0 < Z(Ξ) < ∞`, and the good event is contained in the energy test
(Fact 9).
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev.Mass

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-- **Fact 9**, last part: the good event is contained in the energy test. -/
theorem goodEv_subset_energyTest (c : Consts) (hn : 0 < n) : goodEv c n ⊆ energyTest c n := by
  intro z hz
  obtain ⟨hx, he⟩ := hz
  refine ⟨(hx (lastLvl n)).1, (hx (lastLvl n)).2, fun p => ?_⟩
  have h := he (lastLvl n) p
  have e : energy z.1 (lastLvl n) p z.2 =
      angF z.1 (lastLvl n) p (dir z.2) / ((n : ℝ) * aa n (lastLvl n) p ^ 2) := by
    unfold energy
    rw [fieldp_eq_Ccut_mul, Ccut_eq_one_of_shell hn hx, one_mul]
  rw [e] at h
  exact h

/-! ## Bounds on the weight -/

/-- A bound for the total load. -/
noncomputable def Kw (c : Consts) (n : ℕ) : ℝ :=
  ∑ i : Lvl n, 2 * ((n : ℝ) * beta c n i ^ 2 / lamN c n)

lemma abs_phiTrunc_le_two (t : ℝ) : |phiTrunc t| ≤ 2 := by
  by_cases h : |t| ≤ 2
  · exact (abs_phiTrunc_le_abs t).trans h
  · -- beyond `2` the derivative vanishes
    have h2 : 2 < |t| := not_le.1 h
    have hD : ∀ s : ℝ, 2 ≤ |s| → phiD s = 0 := fun s hs => G2_of_nonpos (by linarith) _
    have hc : Continuous phiD := contDiff_phiD.continuous
    have hint : ∀ a b : ℝ, IntervalIntegrable phiD MeasureTheory.volume a b :=
      fun a b => hc.intervalIntegrable a b
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h2
      have hz : ∫ s in (2 : ℝ)..t, phiD s = 0 := by
        have h0 : Set.EqOn phiD (fun _ => (0 : ℝ)) (Set.uIcc 2 t) := by
          intro s hs
          rw [Set.uIcc_of_le h2.le] at hs
          exact hD s (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
        rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_const, smul_zero]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 2) (hint 2 t)
      rw [hz, add_zero] at hsplit
      rw [phiTrunc_eq, ← hsplit]
      have := abs_phiTrunc_le_abs 2
      rw [phiTrunc_eq] at this
      simpa using this
    · rw [abs_of_neg ht] at h2
      have hz : ∫ s in (-2 : ℝ)..t, phiD s = 0 := by
        have h0 : Set.EqOn phiD (fun _ => (0 : ℝ)) (Set.uIcc (-2) t) := by
          intro s hs
          rw [Set.uIcc_of_ge (by linarith)] at hs
          exact hD s (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
        rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_const, smul_zero]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 (-2)) (hint (-2) t)
      rw [hz, add_zero] at hsplit
      rw [phiTrunc_eq, ← hsplit]
      have := abs_phiTrunc_le_abs (-2)
      rw [phiTrunc_eq] at this
      simpa using this

lemma abs_Ucut_le_const (c : Consts) (hlam : 0 < lamN c n) (i : ℕ) (s : ℝ) :
    |Ucut c n i s| ≤ 2 * ((n : ℝ) * beta c n i ^ 2 / lamN c n) := by
  have hA : 0 ≤ (n : ℝ) * beta c n i ^ 2 / lamN c n := div_nonneg (by positivity) hlam.le
  unfold Ucut
  rw [abs_mul, abs_of_nonneg hA]
  have h := mul_le_mul_of_nonneg_left
    (abs_phiTrunc_le_two (lamN c n * s / ((n : ℝ) * beta c n i))) hA
  linarith

lemma abs_load_sum_le (c : Consts) (hlam : 0 < lamN c n) (Ξ : Coef n) (x : Point (dn n)) :
    |∑ i : Lvl n, gateProd c Ξ i x * Ucut c n i (field Ξ i x)| ≤ Kw c n := by
  unfold Kw
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (gateProd_nonneg c Ξ i x)]
  calc gateProd c Ξ i x * |Ucut c n i (field Ξ i x)|
      ≤ 1 * |Ucut c n i (field Ξ i x)| :=
        mul_le_mul_of_nonneg_right (gateProd_le_one c Ξ i x) (abs_nonneg _)
    _ = |Ucut c n i (field Ξ i x)| := one_mul _
    _ ≤ 2 * ((n : ℝ) * beta c n i ^ 2 / lamN c n) := abs_Ucut_le_const c hlam i _

lemma wt_le (c : Consts) (hlam : 0 < lamN c n) (Ξ : Coef n) (x : Point (dn n)) :
    wt c Ξ x ≤ Real.exp (Kw c n) := by
  unfold wt
  have h := abs_load_sum_le c hlam Ξ x
  exact Real.exp_le_exp.2 (by linarith [neg_abs_le (∑ i : Lvl n,
    gateProd c Ξ i x * Ucut c n i (field Ξ i x))])

lemma le_wt (c : Consts) (hlam : 0 < lamN c n) (Ξ : Coef n) (x : Point (dn n)) :
    Real.exp (-Kw c n) ≤ wt c Ξ x := by
  unfold wt
  have h := abs_load_sum_le c hlam Ξ x
  exact Real.exp_le_exp.2 (by linarith [le_abs_self (∑ i : Lvl n,
    gateProd c Ξ i x * Ucut c n i (field Ξ i x))])

lemma Zmass_ne_top (c : Consts) (hlam : 0 < lamN c n) (Ξ : Coef n) : Zmass c Ξ ≠ ∞ := by
  have hone : ∫⁻ _x, (1 : ℝ≥0∞) ∂gammaN n = 1 := lintegral_one_gibbs_Bq (dn n)
  have h : Zmass c Ξ ≤ ENNReal.ofReal (Real.exp (Kw c n)) := by
    unfold Zmass
    calc ∫⁻ x, ENNReal.ofReal (wt c Ξ x) ∂gammaN n
        ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp (Kw c n)) * 1 ∂gammaN n :=
          lintegral_mono fun x => by
            rw [mul_one]
            exact ENNReal.ofReal_le_ofReal (wt_le c hlam Ξ x)
      _ = ENNReal.ofReal (Real.exp (Kw c n)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hone, mul_one]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

lemma Zmass_ne_zero (c : Consts) (hlam : 0 < lamN c n) (Ξ : Coef n) : Zmass c Ξ ≠ 0 := by
  have hone : ∫⁻ _x, (1 : ℝ≥0∞) ∂gammaN n = 1 := lintegral_one_gibbs_Bq (dn n)
  have h : ENNReal.ofReal (Real.exp (-Kw c n)) ≤ Zmass c Ξ := by
    unfold Zmass
    calc ENNReal.ofReal (Real.exp (-Kw c n))
        = ∫⁻ _x, ENNReal.ofReal (Real.exp (-Kw c n)) * 1 ∂gammaN n := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hone, mul_one]
      _ ≤ ∫⁻ x, ENNReal.ofReal (wt c Ξ x) ∂gammaN n :=
          lintegral_mono fun x => by
            rw [mul_one]
            exact ENNReal.ofReal_le_ofReal (le_wt c hlam Ξ x)
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) h).ne'

/-! ## The target -/

lemma gibbsDensity_Vhard (c : Consts) (Ξ : Coef n) (x : Point (dn n)) :
    gibbsDensity (Vhard c Ξ) x = gibbsDensity (Bq (d := dn n)) x * ENNReal.ofReal (wt c Ξ x) := by
  have hf : Finset.univ.filter (fun j : Lvl n => (j : ℕ) < hh n + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.2
  unfold gibbsDensity Vhard Vpre wt
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hf]
  congr 2
  ring

/-- `π^Ξ(S) = Z(Ξ)^{-1} ∫_S w(Ξ, x) dγ_n(x)`. -/
theorem piHard_apply (c : Consts) (Ξ : Coef n) {S : Set (Point (dn n))} (hS : MeasurableSet S) :
    piHard c Ξ S = (Zmass c Ξ)⁻¹ * ∫⁻ x in S, ENNReal.ofReal (wt c Ξ x) ∂gammaN n := by
  obtain ⟨ZB, hZB⟩ : ∃ ZB : ℝ≥0∞, ZB = partition (Bq (d := dn n)) := ⟨_, rfl⟩
  have hZB0 : ZB ≠ 0 := by
    rw [hZB, partition_Bq]
    exact (ENNReal.ofReal_pos.2 (prod_sqrt_pos _)).ne'
  have hZBt : ZB ≠ ∞ := by
    rw [hZB, partition_Bq]
    exact ENNReal.ofReal_ne_top
  have key : ∀ F : Point (dn n) → ℝ≥0∞,
      ∫⁻ x, gibbsDensity (Bq (d := dn n)) x * F x = ZB * ∫⁻ x, F x ∂gammaN n := by
    intro F
    have h := lintegral_gibbs_Bq (dn n) F
    have h' : ∫⁻ x, F x ∂gammaN n =
        ZB⁻¹ * ∫⁻ x, gibbsDensity (Bq (d := dn n)) x * F x := by
      rw [hZB]
      exact h
    rw [h', ← mul_assoc, ENNReal.mul_inv_cancel hZB0 hZBt, one_mul]
  have hpart : partition (Vhard c Ξ) = ZB * Zmass c Ξ := by
    have h1 : partition (Vhard c Ξ) = ∫⁻ x, gibbsDensity (Vhard c Ξ) x := rfl
    rw [h1]
    simp only [gibbsDensity_Vhard]
    rw [key]
    rfl
  have hset : (volume.withDensity (gibbsDensity (Vhard c Ξ))) S =
      ZB * ∫⁻ x in S, ENNReal.ofReal (wt c Ξ x) ∂gammaN n := by
    rw [withDensity_apply _ hS, ← lintegral_indicator hS, ← lintegral_indicator hS, ← key]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, gibbsDensity_Vhard]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hpi : piHard c Ξ S =
      (partition (Vhard c Ξ))⁻¹ * (volume.withDensity (gibbsDensity (Vhard c Ξ))) S := rfl
  rw [hpi, hpart, hset, ENNReal.mul_inv (Or.inl hZB0) (Or.inl hZBt)]
  calc ZB⁻¹ * (Zmass c Ξ)⁻¹ * (ZB * ∫⁻ x in S, ENNReal.ofReal (wt c Ξ x) ∂gammaN n)
      = ZB⁻¹ * ZB * ((Zmass c Ξ)⁻¹ * ∫⁻ x in S, ENNReal.ofReal (wt c Ξ x) ∂gammaN n) := by ring
    _ = (Zmass c Ξ)⁻¹ * ∫⁻ x in S, ENNReal.ofReal (wt c Ξ x) ∂gammaN n := by
        rw [ENNReal.inv_mul_cancel hZB0 hZBt, one_mul]

end SampQueryLB.Dev.Mass

end

-- ==================== P2M.SampQueryLB.Warm.Compare ====================

section

/-!
# Comparison of the target with the reference law (the core of Lemma 7.2)

Zhou, Suzuki, arXiv:2611.05813, proof of Lemma 7.2, paragraphs *Control of the weights and
normalizers* and *Comparison with a target sample* (pp. 61–62).

For a measurable `Φ(Ξ, x) ∈ [0, 1]`,

`E_Ξ ∫ Φ dπ^Ξ ≤ M⁻¹ E_Ξ ∫ L^Ξ Φ dγ_n + E|1 − Z/M| + M⁻¹ E ∫ |w − L| dγ_n`,

with `L^Ξ(x) = exp(−Σ_i β_i H_i^Ξ(x))`. By Lemma 6.2 and Lemma 6.3 the last two terms are at most
`√(κ + 2η) + η` and `2η`. Absolute values of differences are written as
`adiff a b = (a − b) + (b − a)` in `ℝ≥0∞`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Tensor SampQueryLB.Dev.Mass
  OAI.LogConcaveSampling

/-! ## Absolute differences in `ℝ≥0∞` -/

/-- `|a − b|` in `ℝ≥0∞`. -/
noncomputable def adiff (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) + (b - a)

lemma le_add_adiff (a b : ℝ≥0∞) : a ≤ b + adiff a b := by
  unfold adiff
  calc a ≤ a - b + b := le_tsub_add
    _ = b + (a - b) := add_comm _ _
    _ ≤ b + (a - b + (b - a)) := add_le_add le_rfl le_self_add

lemma adiff_le_add (a b : ℝ≥0∞) : adiff a b ≤ a + b :=
  add_le_add tsub_le_self tsub_le_self

lemma adiff_self (a : ℝ≥0∞) : adiff a a = 0 := by
  unfold adiff
  rw [tsub_self, add_zero]

lemma adiff_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    adiff (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  unfold adiff
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add, ← ENNReal.ofReal_sub _ ha,
      abs_of_nonpos (by linarith)]
    congr 1
    ring
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero, ← ENNReal.ofReal_sub _ hb,
      abs_of_nonneg (by linarith)]

lemma adiff_one_add_le (a b : ℝ≥0∞) : adiff 1 (a + b) ≤ adiff 1 a + b := by
  unfold adiff
  have h1 : 1 - (a + b) ≤ 1 - a := tsub_le_tsub_left le_self_add 1
  have h2 : a + b - 1 ≤ a - 1 + b := by
    rw [tsub_le_iff_right]
    calc a + b ≤ a - 1 + 1 + b := add_le_add le_tsub_add le_rfl
      _ = a - 1 + b + 1 := by ring
  calc 1 - (a + b) + (a + b - 1) ≤ 1 - a + (a - 1 + b) := add_le_add h1 h2
    _ = 1 - a + (a - 1) + b := by ring

lemma measurable_adiff {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => adiff (f x) (g x) :=
  (hf.sub hg).add (hg.sub hf)

variable {n : ℕ}

/-! ## The target as a weighted Gaussian, for integrals -/

lemma measurable_wt_right (c : Consts) (Ξ : Coef n) :
    Measurable fun x : Point (dn n) => ENNReal.ofReal (wt c Ξ x) := by
  have h := (measurable_wt_joint (n := n) c).comp
    (measurable_prodMk_left (x := Ξ) (β := Point (dn n)))
  exact h

lemma lintegral_piHard (c : Consts) (Ξ : Coef n) {G : Point (dn n) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂piHard c Ξ =
      (Zmass c Ξ)⁻¹ * ∫⁻ x, ENNReal.ofReal (wt c Ξ x) * G x ∂gammaN n := by
  have hW := measurable_wt_right c Ξ
  have hmeq : piHard c Ξ =
      (Zmass c Ξ)⁻¹ • (gammaN n).withDensity fun x => ENNReal.ofReal (wt c Ξ x) := by
    refine Measure.ext fun S hS => ?_
    rw [piHard_apply c Ξ hS, Measure.smul_apply, withDensity_apply _ hS, smul_eq_mul]
  rw [hmeq, lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ hW hG]
  rfl

lemma isProbabilityMeasure_piHard (c : Consts) (hlam : 0 < lamN c n) (Ξ : Coef n) :
    IsProbabilityMeasure (piHard c Ξ) := by
  constructor
  rw [piHard_apply c Ξ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel (Zmass_ne_zero c hlam Ξ) (Zmass_ne_top c hlam Ξ)

/-- The comparison for one coefficient vector. -/
lemma lintegral_piHard_le (c : Consts) (hlam : 0 < lamN c n) (Ξ : Coef n)
    {Φ : Point (dn n) → ℝ≥0∞} (hΦ : Measurable Φ) (hΦ1 : ∀ x, Φ x ≤ 1) (M : ℝ≥0∞) :
    ∫⁻ x, Φ x ∂piHard c Ξ ≤
      M⁻¹ * ∫⁻ x, linW c (Ξ, x) * Φ x ∂gammaN n + adiff 1 (Zmass c Ξ * M⁻¹) +
        M⁻¹ * ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ≥0∞, Z = Zmass c Ξ := ⟨_, rfl⟩
  have hZ0 : Z ≠ 0 := by
    rw [hZdef]
    exact Zmass_ne_zero c hlam Ξ
  have hZt : Z ≠ ⊤ := by
    rw [hZdef]
    exact Zmass_ne_top c hlam Ξ
  have hW := measurable_wt_right c Ξ
  have hL := measurable_linW_right c Ξ
  have hD : Measurable fun x : Point (dn n) =>
      adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) := measurable_adiff hW hL
  have hWint : ∫⁻ x, ENNReal.ofReal (wt c Ξ x) ∂gammaN n = Z := by
    rw [hZdef]
    rfl
  -- pointwise
  have hpt : ∀ x : Point (dn n), Z⁻¹ * (ENNReal.ofReal (wt c Ξ x) * Φ x) ≤
      M⁻¹ * (linW c (Ξ, x) * Φ x) + adiff Z⁻¹ M⁻¹ * ENNReal.ofReal (wt c Ξ x) +
        M⁻¹ * adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) := by
    intro x
    obtain ⟨W, hWd⟩ : ∃ W : ℝ≥0∞, W = ENNReal.ofReal (wt c Ξ x) := ⟨_, rfl⟩
    obtain ⟨L, hLd⟩ : ∃ L : ℝ≥0∞, L = linW c (Ξ, x) := ⟨_, rfl⟩
    rw [← hWd, ← hLd]
    have hphi := hΦ1 x
    have h1 : Z⁻¹ * (W * Φ x) ≤ (M⁻¹ + adiff Z⁻¹ M⁻¹) * (W * Φ x) :=
      mul_le_mul' (le_add_adiff _ _) le_rfl
    have h2 : W * Φ x ≤ (L + adiff W L) * Φ x := mul_le_mul' (le_add_adiff _ _) le_rfl
    have h3 : adiff Z⁻¹ M⁻¹ * (W * Φ x) ≤ adiff Z⁻¹ M⁻¹ * W := by
      calc adiff Z⁻¹ M⁻¹ * (W * Φ x) ≤ adiff Z⁻¹ M⁻¹ * (W * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hphi)
        _ = adiff Z⁻¹ M⁻¹ * W := by rw [mul_one]
    have h4 : M⁻¹ * (adiff W L * Φ x) ≤ M⁻¹ * adiff W L := by
      calc M⁻¹ * (adiff W L * Φ x) ≤ M⁻¹ * (adiff W L * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hphi)
        _ = M⁻¹ * adiff W L := by rw [mul_one]
    calc Z⁻¹ * (W * Φ x) ≤ (M⁻¹ + adiff Z⁻¹ M⁻¹) * (W * Φ x) := h1
      _ = M⁻¹ * (W * Φ x) + adiff Z⁻¹ M⁻¹ * (W * Φ x) := add_mul _ _ _
      _ ≤ M⁻¹ * ((L + adiff W L) * Φ x) + adiff Z⁻¹ M⁻¹ * W :=
          add_le_add (mul_le_mul' le_rfl h2) h3
      _ = M⁻¹ * (L * Φ x) + M⁻¹ * (adiff W L * Φ x) + adiff Z⁻¹ M⁻¹ * W := by ring
      _ ≤ M⁻¹ * (L * Φ x) + M⁻¹ * adiff W L + adiff Z⁻¹ M⁻¹ * W :=
          add_le_add (add_le_add le_rfl h4) le_rfl
      _ = M⁻¹ * (L * Φ x) + adiff Z⁻¹ M⁻¹ * W + M⁻¹ * adiff W L := by ring
  -- the constant in front of `∫ w`
  have hconst : adiff Z⁻¹ M⁻¹ * Z = adiff 1 (Z * M⁻¹) := by
    unfold adiff
    rw [add_mul, ENNReal.sub_mul (fun _ _ => hZt), ENNReal.sub_mul (fun _ _ => hZt),
      ENNReal.inv_mul_cancel hZ0 hZt, mul_comm M⁻¹ Z]
  rw [lintegral_piHard c Ξ hΦ, ← hZdef]
  calc Z⁻¹ * ∫⁻ x, ENNReal.ofReal (wt c Ξ x) * Φ x ∂gammaN n
      = ∫⁻ x, Z⁻¹ * (ENNReal.ofReal (wt c Ξ x) * Φ x) ∂gammaN n :=
        (lintegral_const_mul _ (hW.mul hΦ)).symm
    _ ≤ ∫⁻ x, (M⁻¹ * (linW c (Ξ, x) * Φ x) + adiff Z⁻¹ M⁻¹ * ENNReal.ofReal (wt c Ξ x) +
          M⁻¹ * adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x))) ∂gammaN n :=
        lintegral_mono hpt
    _ = M⁻¹ * ∫⁻ x, linW c (Ξ, x) * Φ x ∂gammaN n + adiff Z⁻¹ M⁻¹ * Z +
          M⁻¹ * ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n := by
        have hLΦ : Measurable fun x : Point (dn n) => linW c (Ξ, x) * Φ x := hL.mul hΦ
        rw [lintegral_add_right _ (hD.const_mul _), lintegral_add_right _ (hW.const_mul _),
          lintegral_const_mul _ hLΦ, lintegral_const_mul _ hW, lintegral_const_mul _ hD,
          hWint]
    _ = M⁻¹ * ∫⁻ x, linW c (Ξ, x) * Φ x ∂gammaN n + adiff 1 (Z * M⁻¹) +
          M⁻¹ * ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n := by
        rw [hconst]

/-! ## The weights off the good event -/

lemma adiff_wt_linW_le (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i) (hlam : 0 < lamN c n)
    (hlam1 : lamN c n ≤ 1 / 2) (Ξ : Coef n) (x : Point (dn n)) :
    adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ≤
      {x : Point (dn n) | (Ξ, x) ∉ goodEv c n}.indicator
          (fun x => ENNReal.ofReal (wt c Ξ x)) x +
        {x : Point (dn n) | (Ξ, x) ∉ goodEv c n}.indicator (fun x => linW c (Ξ, x)) x := by
  by_cases h : (Ξ, x) ∈ goodEv c n
  · have hx : x ∉ {x : Point (dn n) | (Ξ, x) ∉ goodEv c n} := fun hc => hc h
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, linW_eq,
      wt_eq_of_good c hn hβ hlam hlam1 h.1 h.2, adiff_self]
    exact bot_le
  · have hx : x ∈ {x : Point (dn n) | (Ξ, x) ∉ goodEv c n} := h
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact adiff_le_add _ _

/-- The integral of the linear weight off the good event. -/
noncomputable def Lbad (c : Consts) (Ξ : Coef n) : ℝ≥0∞ :=
  ∫⁻ x, {x : Point (dn n) | (Ξ, x) ∉ goodEv c n}.indicator (fun x => linW c (Ξ, x)) x ∂gammaN n

lemma measurable_Lbad (c : Consts) : Measurable fun Ξ : Coef n => Lbad c Ξ := by
  have := isProbabilityMeasure_gammaN n
  have hF : Measurable ((goodEv c n)ᶜ.indicator (linW (n := n) c)) :=
    (measurable_linW c).indicator (measurableSet_goodEv c n).compl
  have h := hF.lintegral_prod_right' (ν := gammaN n)
  have he : (fun Ξ : Coef n => Lbad c Ξ) =
      fun Ξ => ∫⁻ x, (goodEv c n)ᶜ.indicator (linW (n := n) c) (Ξ, x) ∂gammaN n := by
    funext Ξ
    unfold Lbad
    refine lintegral_congr fun x => ?_
    by_cases hx : (Ξ, x) ∈ goodEv c n
    · rw [Set.indicator_of_notMem (show x ∉ {x : Point (dn n) | (Ξ, x) ∉ goodEv c n} from
        fun hc => hc hx), Set.indicator_of_notMem (show (Ξ, x) ∉ (goodEv c n)ᶜ from
          fun hc => hc hx)]
    · rw [Set.indicator_of_mem (show x ∈ {x : Point (dn n) | (Ξ, x) ∉ goodEv c n} from hx),
        Set.indicator_of_mem (show (Ξ, x) ∈ (goodEv c n)ᶜ from hx)]
  rw [he]
  exact h

lemma Zgood_add_Lbad (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i) (hlam : 0 < lamN c n)
    (hlam1 : lamN c n ≤ 1 / 2) (Ξ : Coef n) :
    Zgood c Ξ + Lbad c Ξ = ∫⁻ x, linW c (Ξ, x) ∂gammaN n := by
  have hsec : MeasurableSet {x : Point (dn n) | (Ξ, x) ∈ goodEv c n} :=
    measurable_prodMk_left (measurableSet_goodEv c n)
  have hL := measurable_linW_right c Ξ
  have hZ : Zgood c Ξ = ∫⁻ x, {x : Point (dn n) | (Ξ, x) ∈ goodEv c n}.indicator
      (fun x => linW c (Ξ, x)) x ∂gammaN n := by
    unfold Zgood
    refine lintegral_congr fun x => ?_
    by_cases hx : (Ξ, x) ∈ goodEv c n
    · rw [Set.indicator_of_mem (show x ∈ {x : Point (dn n) | (Ξ, x) ∈ goodEv c n} from hx),
        Set.indicator_of_mem (show x ∈ {x : Point (dn n) | (Ξ, x) ∈ goodEv c n} from hx),
        linW_eq, wt_eq_of_good c hn hβ hlam hlam1 hx.1 hx.2]
    · rw [Set.indicator_of_notMem (show x ∉ {x : Point (dn n) | (Ξ, x) ∈ goodEv c n} from hx),
        Set.indicator_of_notMem (show x ∉ {x : Point (dn n) | (Ξ, x) ∈ goodEv c n} from hx)]
  have hadd := lintegral_add_left (μ := gammaN n) (hL.indicator hsec)
    ({x : Point (dn n) | (Ξ, x) ∉ goodEv c n}.indicator fun x => linW c (Ξ, x))
  rw [hZ]
  unfold Lbad
  rw [← hadd]
  refine lintegral_congr fun x => ?_
  exact Set.indicator_self_add_compl_apply {x : Point (dn n) | (Ξ, x) ∈ goodEv c n}
    (fun x => linW c (Ξ, x)) x

/-- `E ∫ L dγ_n = M`. -/
lemma lintegral_linW_eq_Mmass (c : Consts) :
    ∫⁻ Ξ, ∫⁻ x, linW c (Ξ, x) ∂gammaN n ∂mu n = Mmass c n := by
  have := isProbabilityMeasure_mu n
  have := isProbabilityMeasure_gammaN n
  have hm : AEMeasurable (Function.uncurry fun (Ξ : Coef n) (x : Point (dn n)) => linW c (Ξ, x))
      ((mu n).prod (gammaN n)) := (measurable_linW c).aemeasurable
  rw [lintegral_lintegral_swap hm]
  rfl

/-- `E ∫ |w − L| dγ_n ≤ 2 η M`. -/
theorem lintegral_adiff_wt_le (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i)
    (hlam : 0 < lamN c n) (hlam1 : lamN c n ≤ 1 / 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hG : ENNReal.ofReal (1 - η) * Mmass c n ≤ ∫⁻ Ξ, Zgood c Ξ ∂mu n)
    (hB : ∫⁻ Ξ, Zbad c Ξ ∂mu n ≤ ENNReal.ofReal η * Mmass c n) :
    ∫⁻ Ξ, ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n ∂mu n ≤
      2 * (ENNReal.ofReal η * Mmass c n) := by
  have hMt : Mmass c n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Mmass_le c n)
  have hsum : ∫⁻ Ξ, Zgood c Ξ ∂mu n + ∫⁻ Ξ, Lbad c Ξ ∂mu n = Mmass c n := by
    rw [← lintegral_add_left (measurable_Zgood c), ← lintegral_linW_eq_Mmass c]
    exact lintegral_congr fun Ξ => Zgood_add_Lbad c hn hβ hlam hlam1 Ξ
  have hGfin : ∫⁻ Ξ, Zgood c Ξ ∂mu n ≠ ⊤ := by
    refine ne_top_of_le_ne_top hMt ?_
    rw [← hsum]
    exact le_self_add
  have hone : ENNReal.ofReal (1 - η) + ENNReal.ofReal η = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hη0, sub_add_cancel, ENNReal.ofReal_one]
  have hLb : ∫⁻ Ξ, Lbad c Ξ ∂mu n ≤ ENNReal.ofReal η * Mmass c n := by
    have hle : ∫⁻ Ξ, Zgood c Ξ ∂mu n + ∫⁻ Ξ, Lbad c Ξ ∂mu n ≤
        ∫⁻ Ξ, Zgood c Ξ ∂mu n + ENNReal.ofReal η * Mmass c n := by
      calc ∫⁻ Ξ, Zgood c Ξ ∂mu n + ∫⁻ Ξ, Lbad c Ξ ∂mu n = Mmass c n := hsum
        _ = ENNReal.ofReal (1 - η) * Mmass c n + ENNReal.ofReal η * Mmass c n := by
            rw [← add_mul, hone, one_mul]
        _ ≤ ∫⁻ Ξ, Zgood c Ξ ∂mu n + ENNReal.ofReal η * Mmass c n := add_le_add hG le_rfl
    exact (ENNReal.add_le_add_iff_left hGfin).1 hle
  have hpt : ∀ Ξ : Coef n,
      ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n ≤
        Zbad c Ξ + Lbad c Ξ := by
    intro Ξ
    have hsec : MeasurableSet {x : Point (dn n) | (Ξ, x) ∉ goodEv c n} :=
      (measurable_prodMk_left (measurableSet_goodEv c n)).compl
    have hW := measurable_wt_right c Ξ
    unfold Zbad Lbad
    rw [← lintegral_add_left (hW.indicator hsec)]
    exact lintegral_mono fun x => adiff_wt_linW_le c hn hβ hlam hlam1 Ξ x
  calc ∫⁻ Ξ, ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n ∂mu n
      ≤ ∫⁻ Ξ, (Zbad c Ξ + Lbad c Ξ) ∂mu n := lintegral_mono hpt
    _ = ∫⁻ Ξ, Zbad c Ξ ∂mu n + ∫⁻ Ξ, Lbad c Ξ ∂mu n :=
        lintegral_add_right _ (measurable_Lbad c)
    _ ≤ ENNReal.ofReal η * Mmass c n + ENNReal.ofReal η * Mmass c n := add_le_add hB hLb
    _ = 2 * (ENNReal.ofReal η * Mmass c n) := (two_mul _).symm

/-! ## The normalizer -/

/-- A second-moment bound for `E|1 − y|`. -/
lemma lintegral_abs_one_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {y : α → ℝ} (hy : Measurable y) (hy0 : ∀ a, 0 ≤ y a) {η κ' : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hκ' : 0 ≤ κ')
    (h1 : ENNReal.ofReal (1 - η) ≤ ∫⁻ a, ENNReal.ofReal (y a) ∂μ)
    (h2 : ∫⁻ a, ENNReal.ofReal (y a ^ 2) ∂μ ≤ ENNReal.ofReal (1 + κ')) :
    ∫⁻ a, ENNReal.ofReal |1 - y a| ∂μ ≤ ENNReal.ofReal (Real.sqrt (κ' + 2 * η)) := by
  have hm1 : Measurable fun a => ENNReal.ofReal ((1 - y a) ^ 2) :=
    ((measurable_const.sub hy).pow_const 2).ennreal_ofReal
  have hm2 : Measurable fun a => ENNReal.ofReal (y a) := hy.ennreal_ofReal
  have hm3 : Measurable fun a => ENNReal.ofReal (y a ^ 2) := (hy.pow_const 2).ennreal_ofReal
  have hm4 : Measurable fun a => ENNReal.ofReal |1 - y a| :=
    (measurable_const.sub hy).abs.ennreal_ofReal
  have hκ : 0 ≤ κ' + 2 * η := by linarith
  have hone : ∫⁻ _a, (1 : ℝ≥0∞) ∂μ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  -- the second moment of `1 − y`
  have hX : ∫⁻ a, ENNReal.ofReal ((1 - y a) ^ 2) ∂μ ≤ ENNReal.ofReal (κ' + 2 * η) := by
    have hpt : ∀ a, ENNReal.ofReal ((1 - y a) ^ 2) + 2 * ENNReal.ofReal (y a) =
        1 + ENNReal.ofReal (y a ^ 2) := by
      intro a
      have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal (y a) = ENNReal.ofReal (2 * y a) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp
      rw [e2, ← ENNReal.ofReal_add (sq_nonneg _) (by linarith [hy0 a]), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
      congr 1
      ring
    have hint : ∫⁻ a, ENNReal.ofReal ((1 - y a) ^ 2) ∂μ + 2 * ∫⁻ a, ENNReal.ofReal (y a) ∂μ =
        1 + ∫⁻ a, ENNReal.ofReal (y a ^ 2) ∂μ := by
      rw [← lintegral_const_mul _ hm2, ← lintegral_add_left hm1, lintegral_congr hpt,
        lintegral_add_left measurable_const, hone]
    have hsum : ∫⁻ a, ENNReal.ofReal ((1 - y a) ^ 2) ∂μ + ENNReal.ofReal (2 * (1 - η)) ≤
        ENNReal.ofReal (1 + (1 + κ')) := by
      have e3 : ENNReal.ofReal (2 * (1 - η)) = 2 * ENNReal.ofReal (1 - η) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp
      have h0 : (0 : ℝ) ≤ 1 + κ' := by linarith
      rw [e3, ENNReal.ofReal_add zero_le_one h0, ENNReal.ofReal_one]
      calc ∫⁻ a, ENNReal.ofReal ((1 - y a) ^ 2) ∂μ + 2 * ENNReal.ofReal (1 - η)
          ≤ ∫⁻ a, ENNReal.ofReal ((1 - y a) ^ 2) ∂μ + 2 * ∫⁻ a, ENNReal.ofReal (y a) ∂μ :=
            add_le_add le_rfl (mul_le_mul' le_rfl h1)
        _ = 1 + ∫⁻ a, ENNReal.ofReal (y a ^ 2) ∂μ := hint
        _ ≤ 1 + ENNReal.ofReal (1 + κ') := add_le_add le_rfl h2
    have hfin := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hsum
    rw [← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 2 * (1 - η))] at hfin
    refine hfin.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith
  -- from the second moment to the first
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0∞, A = ∫⁻ a, ENNReal.ofReal |1 - y a| ∂μ := ⟨_, rfl⟩
  have hAfin : A ≠ ⊤ := by
    have hle : A ≤ 1 + ∫⁻ a, ENNReal.ofReal ((1 - y a) ^ 2) ∂μ := by
      have hpt0 : ∀ a, ENNReal.ofReal |1 - y a| ≤ 1 + ENNReal.ofReal ((1 - y a) ^ 2) := by
        intro a
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := sq_nonneg (|1 - y a| - 1)
        have e : (1 - y a) ^ 2 = |1 - y a| ^ 2 := (sq_abs _).symm
        nlinarith [abs_nonneg (1 - y a)]
      rw [hA]
      calc ∫⁻ a, ENNReal.ofReal |1 - y a| ∂μ
          ≤ ∫⁻ a, (1 + ENNReal.ofReal ((1 - y a) ^ 2)) ∂μ := lintegral_mono hpt0
        _ = 1 + ∫⁻ a, ENNReal.ofReal ((1 - y a) ^ 2) ∂μ := by
            rw [lintegral_add_left measurable_const, hone]
    refine ne_top_of_le_ne_top ?_ hle
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = A.toReal := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact ENNReal.toReal_nonneg
  have hAt : A = ENNReal.ofReal t := by
    rw [ht, ENNReal.ofReal_toReal hAfin]
  have hpt2 : ∀ a, ENNReal.ofReal (2 * t) * ENNReal.ofReal |1 - y a| ≤
      ENNReal.ofReal ((1 - y a) ^ 2) + ENNReal.ofReal (t ^ 2) := by
    intro a
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := sq_nonneg (|1 - y a| - t)
    have e : (1 - y a) ^ 2 = |1 - y a| ^ 2 := (sq_abs _).symm
    nlinarith
  have hint2 : ENNReal.ofReal (2 * t) * A ≤ ENNReal.ofReal (κ' + 2 * η) + ENNReal.ofReal (t ^ 2) := by
    rw [hA, ← lintegral_const_mul _ hm4]
    calc ∫⁻ a, ENNReal.ofReal (2 * t) * ENNReal.ofReal |1 - y a| ∂μ
        ≤ ∫⁻ a, (ENNReal.ofReal ((1 - y a) ^ 2) + ENNReal.ofReal (t ^ 2)) ∂μ :=
          lintegral_mono hpt2
      _ = ∫⁻ a, ENNReal.ofReal ((1 - y a) ^ 2) ∂μ + ENNReal.ofReal (t ^ 2) := by
          rw [lintegral_add_left hm1, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (κ' + 2 * η) + ENNReal.ofReal (t ^ 2) := add_le_add hX le_rfl
  rw [hAt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hκ (sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hint2
  rw [← hA, hAt]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  nlinarith

/-- `E|1 − Z/M| ≤ √(κ + 2η) + η`. -/
theorem lintegral_adiff_Zmass_le (c : Consts) (hlam : 0 < lamN c n) {η κ' : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hκ : 0 ≤ κ')
    (hG : ENNReal.ofReal (1 - η) * Mmass c n ≤ ∫⁻ Ξ, Zgood c Ξ ∂mu n)
    (hB : ∫⁻ Ξ, Zbad c Ξ ∂mu n ≤ ENNReal.ofReal η * Mmass c n)
    (hS : ∫⁻ Ξ, Zgood c Ξ ^ 2 ∂mu n ≤ ENNReal.ofReal (1 + κ') * Mmass c n ^ 2) :
    ∫⁻ Ξ, adiff 1 (Zmass c Ξ * (Mmass c n)⁻¹) ∂mu n ≤
      ENNReal.ofReal (Real.sqrt (κ' + 2 * η)) + ENNReal.ofReal η := by
  have := isProbabilityMeasure_mu n
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ≥0∞, M = Mmass c n := ⟨_, rfl⟩
  rw [← hMdef] at hG hB hS ⊢
  have hM0 : M ≠ 0 := by
    rw [hMdef]
    exact (lt_of_lt_of_le zero_lt_one (one_le_Mmass c n)).ne'
  have hMt : M ≠ ⊤ := by
    rw [hMdef]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Mmass_le c n)
  have hMi : M⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hM0
  have hGm := measurable_Zgood (n := n) c
  have hZgfin : ∀ Ξ : Coef n, Zgood c Ξ * M⁻¹ ≠ ⊤ := fun Ξ => by
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top (Zmass_ne_top c hlam Ξ) ?_) hMi
    rw [Zmass_eq_add]
    exact le_self_add
  obtain ⟨y, hy⟩ : ∃ y : Coef n → ℝ, y = fun Ξ => (Zgood c Ξ * M⁻¹).toReal := ⟨_, rfl⟩
  have hym : Measurable y := by
    rw [hy]
    exact (hGm.mul_const _).ennreal_toReal
  have hy0 : ∀ Ξ, 0 ≤ y Ξ := fun Ξ => by
    rw [hy]
    exact ENNReal.toReal_nonneg
  have hyof : ∀ Ξ, ENNReal.ofReal (y Ξ) = Zgood c Ξ * M⁻¹ := fun Ξ => by
    rw [hy]
    exact ENNReal.ofReal_toReal (hZgfin Ξ)
  have h1 : ENNReal.ofReal (1 - η) ≤ ∫⁻ Ξ, ENNReal.ofReal (y Ξ) ∂mu n := by
    rw [lintegral_congr hyof, lintegral_mul_const _ hGm]
    calc ENNReal.ofReal (1 - η) = ENNReal.ofReal (1 - η) * M * M⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hM0 hMt, mul_one]
      _ ≤ (∫⁻ Ξ, Zgood c Ξ ∂mu n) * M⁻¹ := mul_le_mul' hG le_rfl
  have h2 : ∫⁻ Ξ, ENNReal.ofReal (y Ξ ^ 2) ∂mu n ≤ ENNReal.ofReal (1 + κ') := by
    have e : ∀ Ξ, ENNReal.ofReal (y Ξ ^ 2) = Zgood c Ξ ^ 2 * (M⁻¹) ^ 2 := fun Ξ => by
      rw [ENNReal.ofReal_pow (hy0 Ξ), hyof, mul_pow]
    rw [lintegral_congr e, lintegral_mul_const _ (hGm.pow_const 2)]
    calc (∫⁻ Ξ, Zgood c Ξ ^ 2 ∂mu n) * (M⁻¹) ^ 2
        ≤ ENNReal.ofReal (1 + κ') * M ^ 2 * (M⁻¹) ^ 2 := mul_le_mul' hS le_rfl
      _ = ENNReal.ofReal (1 + κ') * (M * M⁻¹) ^ 2 := by
          rw [mul_pow]
          ring
      _ = ENNReal.ofReal (1 + κ') := by
          rw [ENNReal.mul_inv_cancel hM0 hMt, one_pow, mul_one]
  have hmain := lintegral_abs_one_sub_le (mu n) hym hy0 hη0 hη1 hκ h1 h2
  have hpt : ∀ Ξ : Coef n, adiff 1 (Zmass c Ξ * M⁻¹) ≤
      ENNReal.ofReal |1 - y Ξ| + Zbad c Ξ * M⁻¹ := by
    intro Ξ
    rw [Zmass_eq_add, add_mul, ← hyof, ← adiff_ofReal zero_le_one (hy0 Ξ), ENNReal.ofReal_one]
    exact adiff_one_add_le _ _
  have hm4 : Measurable fun Ξ : Coef n => ENNReal.ofReal |1 - y Ξ| :=
    (measurable_const.sub hym).abs.ennreal_ofReal
  calc ∫⁻ Ξ, adiff 1 (Zmass c Ξ * M⁻¹) ∂mu n
      ≤ ∫⁻ Ξ, (ENNReal.ofReal |1 - y Ξ| + Zbad c Ξ * M⁻¹) ∂mu n := lintegral_mono hpt
    _ = ∫⁻ Ξ, ENNReal.ofReal |1 - y Ξ| ∂mu n + (∫⁻ Ξ, Zbad c Ξ ∂mu n) * M⁻¹ := by
        rw [lintegral_add_left hm4, lintegral_mul_const' _ _ hMi]
    _ ≤ ENNReal.ofReal (Real.sqrt (κ' + 2 * η)) + ENNReal.ofReal η * M * M⁻¹ :=
        add_le_add hmain (mul_le_mul' hB le_rfl)
    _ = ENNReal.ofReal (Real.sqrt (κ' + 2 * η)) + ENNReal.ofReal η := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hM0 hMt, mul_one]

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Warm.Run ====================

section

/-!
# Measurability of the run of an algorithm

Zhou, Suzuki, arXiv:2611.05813, §2.2 (the warm-start model) and the last paragraph of the proof of
Lemma 7.2 (p. 62): the transcript and the output are obtained from the potential, the initial
point and the seed by one measurable map.

For a family of potentials `V θ` whose first-order replies `(V θ y, grad V θ y)` are jointly measurable
in `(θ, y)`, the history after `t` rounds, the number of queries, the output and the padded
transcript of a `WarmAlgorithm` are measurable functions of `(θ, x, ω)`.
-/

open MeasureTheory
open scoped ENNReal

namespace SampQueryLB.Dev.Warm

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {d : ℕ}

/-! ## The number of queries and the output -/

lemma numQueries_eq_coe_iff (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ)
    (k : ℕ) :
    A.numQueries V x w = (k : ℕ∞) ↔ A.Stops V x w k ∧ ∀ j < k, ¬ A.Stops V x w j := by
  classical
  unfold WarmAlgorithm.numQueries
  by_cases h : ∃ t, A.Stops V x w t
  · rw [dif_pos h, Nat.cast_inj]
    exact Nat.find_eq_iff h
  · rw [dif_neg h]
    constructor
    · intro hc
      exact absurd hc (ENat.top_ne_coe k)
    · rintro ⟨hk, _⟩
      exact absurd ⟨k, hk⟩ h

lemma numQueries_eq_top_iff (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ) :
    A.numQueries V x w = ⊤ ↔ ∀ t, ¬ A.Stops V x w t := by
  classical
  unfold WarmAlgorithm.numQueries
  by_cases h : ∃ t, A.Stops V x w t
  · rw [dif_pos h]
    constructor
    · intro hc
      exact absurd hc (ENat.coe_ne_top _)
    · intro hc
      obtain ⟨t, ht⟩ := h
      exact absurd ht (hc t)
  · rw [dif_neg h]
    exact ⟨fun _ t ht => h ⟨t, ht⟩, fun _ => rfl⟩

lemma output_of_numQueries (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ)
    {k : ℕ} (h : A.numQueries V x w = (k : ℕ∞)) :
    A.output V x w = A.out k ((x, w), A.history V x w k) := by
  classical
  obtain ⟨hk, hmin⟩ := (numQueries_eq_coe_iff A V x w k).1 h
  have hex : ∃ t, A.Stops V x w t := ⟨k, hk⟩
  have hf : Nat.find hex = k := (Nat.find_eq_iff hex).2 ⟨hk, hmin⟩
  unfold WarmAlgorithm.output
  rw [dif_pos hex, hf]

lemma output_of_top (A : WarmAlgorithm d) (V : Point d → ℝ) (x : Point d) (w : ℝ)
    (h : A.numQueries V x w = ⊤) : A.output V x w = 0 := by
  classical
  have hno : ¬ ∃ t, A.Stops V x w t := fun ⟨t, ht⟩ =>
    (numQueries_eq_top_iff A V x w).1 h t ht
  unfold WarmAlgorithm.output
  rw [dif_neg hno]

/-! ## A countable cover -/

lemma measurable_of_countable_cover {α β ι : Type*} [Countable ι] [MeasurableSpace α]
    [MeasurableSpace β] (f : α → β) (E : ι → Set α) (hE : ∀ i, MeasurableSet (E i))
    (hcov : ∀ x, ∃ i, x ∈ E i) (g : ι → α → β) (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i, ∀ x ∈ E i, f x = g i x) : Measurable f := by
  intro S hS
  have h : f ⁻¹' S = Set.iUnion fun i => E i ∩ g i ⁻¹' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨i, hi, by rw [← hfg i x hi]; exact hx⟩
    · rintro ⟨i, hi, hx⟩
      rw [hfg i x hi]
      exact hx
  rw [h]
  exact MeasurableSet.iUnion fun i => (hE i).inter (hg i hS)

/-! ## Measurable families of potentials -/

variable {Par : Type*} [MeasurableSpace Par]

/-- The first-order replies of the family are jointly measurable. -/
def MeasFamily (V : Par → Point d → ℝ) : Prop :=
  Measurable fun z : Par × Point d => firstOrderReply (V z.1) z.2

variable {V : Par → Point d → ℝ}

theorem measurable_history (A : WarmAlgorithm d) (hV : MeasFamily V) :
    ∀ t : ℕ, Measurable fun z : Par × Point d × ℝ => A.history (V z.1) z.2.1 z.2.2 t
  | 0 => by
      refine measurable_pi_iff.2 fun i => ?_
      exact i.elim0
  | t + 1 => by
      have ih := measurable_history A hV t
      have hpair : Measurable fun z : Par × Point d × ℝ =>
          ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t) :=
        (measurable_snd.fst.prodMk measurable_snd.snd).prodMk ih
      have hq : Measurable fun z : Par × Point d × ℝ =>
          A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t) :=
        (A.query_measurable t).comp hpair
      have hr : Measurable fun z : Par × Point d × ℝ =>
          firstOrderReply (V z.1) (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t)) := by
        have h := hV.comp (measurable_fst.prodMk hq)
        exact h
      refine measurable_pi_iff.2 fun i => ?_
      by_cases hi : (i : ℕ) < t
      · have h1 : (fun z : Par × Point d × ℝ => A.history (V z.1) z.2.1 z.2.2 (t + 1) i) =
            fun z => A.history (V z.1) z.2.1 z.2.2 t ⟨i, hi⟩ := by
          funext z
          show (if h : (i : ℕ) < t then A.history (V z.1) z.2.1 z.2.2 t ⟨i, h⟩
            else (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t),
              firstOrderReply (V z.1)
                (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t)))) = _
          rw [dif_pos hi]
        rw [h1]
        exact (measurable_pi_apply (⟨i, hi⟩ : Fin t)).comp ih
      · have h1 : (fun z : Par × Point d × ℝ => A.history (V z.1) z.2.1 z.2.2 (t + 1) i) =
            fun z => (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t),
              firstOrderReply (V z.1)
                (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t))) := by
          funext z
          show (if h : (i : ℕ) < t then A.history (V z.1) z.2.1 z.2.2 t ⟨i, h⟩
            else (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t),
              firstOrderReply (V z.1)
                (A.query t ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t)))) = _
          rw [dif_neg hi]
        rw [h1]
        exact hq.prodMk hr

lemma measurableSet_stops (A : WarmAlgorithm d) (hV : MeasFamily V) (t : ℕ) :
    MeasurableSet {z : Par × Point d × ℝ | A.Stops (V z.1) z.2.1 z.2.2 t} := by
  have hpair : Measurable fun z : Par × Point d × ℝ =>
      ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 t) :=
    (measurable_snd.fst.prodMk measurable_snd.snd).prodMk (measurable_history A hV t)
  exact hpair (A.stop_measurable t)

lemma measurableSet_numQueries_eq (A : WarmAlgorithm d) (hV : MeasFamily V) (N : ℕ∞) :
    MeasurableSet {z : Par × Point d × ℝ | A.numQueries (V z.1) z.2.1 z.2.2 = N} := by
  induction N using ENat.recTopCoe with
  | top =>
    have h : {z : Par × Point d × ℝ | A.numQueries (V z.1) z.2.1 z.2.2 = ⊤} =
        Set.iInter fun t : ℕ => {z : Par × Point d × ℝ | A.Stops (V z.1) z.2.1 z.2.2 t}ᶜ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
      exact numQueries_eq_top_iff A (V z.1) z.2.1 z.2.2
    rw [h]
    exact MeasurableSet.iInter fun t => (measurableSet_stops A hV t).compl
  | coe k =>
    have h : {z : Par × Point d × ℝ | A.numQueries (V z.1) z.2.1 z.2.2 = (k : ℕ∞)} =
        {z : Par × Point d × ℝ | A.Stops (V z.1) z.2.1 z.2.2 k} ∩
          Set.iInter fun j : ℕ => Set.iInter fun (_ : j < k) =>
            {z : Par × Point d × ℝ | A.Stops (V z.1) z.2.1 z.2.2 j}ᶜ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      exact numQueries_eq_coe_iff A (V z.1) z.2.1 z.2.2 k
    rw [h]
    exact (measurableSet_stops A hV k).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_stops A hV j).compl)

theorem measurable_numQueries (A : WarmAlgorithm d) (hV : MeasFamily V) :
    Measurable fun z : Par × Point d × ℝ => A.numQueries (V z.1) z.2.1 z.2.2 :=
  measurable_to_countable' fun N => measurableSet_numQueries_eq A hV N

theorem measurable_output (A : WarmAlgorithm d) (hV : MeasFamily V) :
    Measurable fun z : Par × Point d × ℝ => A.output (V z.1) z.2.1 z.2.2 := by
  refine measurable_of_countable_cover _
    (fun N : ℕ∞ => {z : Par × Point d × ℝ | A.numQueries (V z.1) z.2.1 z.2.2 = N})
    (fun N => measurableSet_numQueries_eq A hV N) (fun z => ⟨_, rfl⟩)
    (fun N z => if N = ⊤ then (0 : Point d)
      else A.out N.toNat ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 N.toNat))
    (fun N => ?_) (fun N z hz => ?_)
  · by_cases hN : N = ⊤
    · simp only [if_pos hN]
      exact measurable_const
    · simp only [if_neg hN]
      have hpair : Measurable fun z : Par × Point d × ℝ =>
          ((z.2.1, z.2.2), A.history (V z.1) z.2.1 z.2.2 N.toNat) :=
        (measurable_snd.fst.prodMk measurable_snd.snd).prodMk (measurable_history A hV N.toNat)
      exact (A.out_measurable N.toNat).comp hpair
  · have hz' : A.numQueries (V z.1) z.2.1 z.2.2 = N := hz
    by_cases hN : N = ⊤
    · simp only [if_pos hN]
      rw [hN] at hz'
      exact output_of_top A (V z.1) z.2.1 z.2.2 hz'
    · simp only [if_neg hN]
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hN
      rw [← hk] at hz' ⊢
      rw [ENat.toNat_coe]
      exact output_of_numQueries A (V z.1) z.2.1 z.2.2 hz'

theorem measurable_transcript (A : WarmAlgorithm d) (hV : MeasFamily V) (q : ℕ) :
    Measurable fun z : Par × Point d × ℝ => A.transcript (V z.1) z.2.1 z.2.2 q := by
  classical
  have hN := measurable_numQueries A hV
  have hH := measurable_history A hV q
  refine hN.prodMk (measurable_pi_iff.2 fun k => ?_)
  have hset : MeasurableSet {z : Par × Point d × ℝ |
      ((k : ℕ) : ℕ∞) < A.numQueries (V z.1) z.2.1 z.2.2} :=
    hN (MeasurableSpace.measurableSet_top (s := {N : ℕ∞ | ((k : ℕ) : ℕ∞) < N}))
  exact Measurable.ite hset ((measurable_pi_apply k).comp hH) measurable_const

end SampQueryLB.Dev.Warm

end

-- ==================== P2M.SampQueryLB.Warm.HardRun ====================

section

/-!
# Runs on the hard family

Zhou, Suzuki, arXiv:2611.05813, §7.1 and the end of the proof of Lemma 7.2 (pp. 56–62): for the
hard family `Ξ ↦ V^Ξ_h` the first-order replies are jointly measurable in `(Ξ, y)`, so the outcome
`(Ξ, v, x0, ω, transcript, output)` of a run is a measurable function of `(Ξ, v, x0, ω)`. The mean
shift `(β_i Φ_{i,p}(x0))` is a continuous function of `x0`, and the admissible event is closed.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Tensor SampQueryLB.Dev.Mass
  SampQueryLB.Dev.Warm OAI.LogConcaveSampling

variable {n : ℕ}

lemma measFamily_Vhard (c : Consts) : MeasFamily (fun Ξ : Coef n => Vhard c Ξ) := by
  have h1 : Measurable fun z : Coef n × Point (dn n) => Vpre c z.1 (hh n + 1) z.2 :=
    (contDiff_Vpre_joint c (hh n + 1)).continuous.measurable
  have h2 := measurable_gradient_Vpre (n := n) c (hh n + 1)
  have h := h1.prodMk h2
  exact h

/-- **The outcome of a run is measurable.** -/
theorem measurable_outcome (c : Consts) (A : WarmAlgorithm (dn n)) (q : ℕ) :
    Measurable fun z : Coef n × Point n × Point (dn n) × ℝ =>
      outcome c A q z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have hV := measFamily_Vhard (n := n) c
  have hproj : Measurable fun z : Coef n × Point n × Point (dn n) × ℝ =>
      ((z.1, z.2.2.1, z.2.2.2) : Coef n × Point (dn n) × ℝ) :=
    measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)
  have hT := (measurable_transcript A hV q).comp hproj
  have hO := (measurable_output A hV).comp hproj
  have h := (measurable_fst (α := Coef n) (β := Point n × Point (dn n) × ℝ)).prodMk
    ((measurable_snd (α := Coef n) (β := Point n × Point (dn n) × ℝ)).fst.prodMk
      ((measurable_snd (α := Coef n) (β := Point n × Point (dn n) × ℝ)).snd.fst.prodMk
        ((measurable_snd (α := Coef n) (β := Point n × Point (dn n) × ℝ)).snd.snd.prodMk
          (hT.prodMk hO))))
  exact h

/-! ## The mean shift -/

lemma shift_eq_tiltVec (c : Consts) (x : Point (dn n)) : shift c x = tiltVec c x := by
  unfold shift tiltVec featLevel
  exact Finset.sum_congr rfl fun i _ => Finset.smul_sum.symm

lemma continuous_shift (c : Consts) : Continuous fun x : Point (dn n) => shift c x := by
  have hterm : ∀ (i : Lvl n) (p : Deg n),
      Continuous fun x : Point (dn n) => beta c n i • feat i p x := fun i p => by
    have hf : Continuous fun x : Point (dn n) => feat i p x := (contDiff_feat i p).continuous
    exact hf.const_smul (beta c n i)
  unfold shift
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun p _ => hterm i p

lemma continuous_tiltVec (c : Consts) : Continuous fun x : Point (dn n) => tiltVec c x := by
  have h : (fun x : Point (dn n) => tiltVec c x) = fun x => shift c x :=
    funext fun x => (shift_eq_tiltVec c x).symm
  rw [h]
  exact continuous_shift c

/-! ## The admissible event -/

lemma continuous_angF_left (i : Lvl n) (p : Deg n) (u : Lvl n → Point n) :
    Continuous fun Ξ : Coef n => angF Ξ i p u := by
  unfold angF
  refine continuous_const.mul (continuous_finset_sum _ fun ι _ => ?_)
  exact ((EuclideanSpace.proj (⟨(i, p), ι⟩ : CIdx n) : Coef n →L[ℝ] ℝ).continuous).mul
    continuous_const

lemma isClosed_Eadm (c : Consts) (n : ℕ) : IsClosed (Eadm c n) := by
  have h : Eadm c n = Set.iInter fun i : Lvl n => Set.iInter fun p : Deg n =>
      Set.iInter fun u : Lvl n → Point n => Set.iInter fun (_ : ∀ j, i ≤ j → ‖u j‖ = 1) =>
        {Ξ : Coef n | |angF Ξ i p u| ≤ c.Cf * n * aa n i p *
          Real.sqrt (((hh n - i + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n i))} := by
    ext Ξ
    simp only [Eadm, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun p => isClosed_iInter fun u =>
    isClosed_iInter fun _ =>
      isClosed_le (continuous_abs.comp (continuous_angF_left i p u)) continuous_const

lemma measurableSet_Eadm (c : Consts) (n : ℕ) : MeasurableSet (Eadm c n) :=
  (isClosed_Eadm c n).measurableSet

/-! ## Conditional measures -/

lemma cond_univ_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    (μ[|s]) Set.univ ≤ 1 := by
  rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

lemma isFiniteMeasure_cond {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    IsFiniteMeasure (μ[|s]) :=
  ⟨lt_of_le_of_lt (cond_univ_le_one μ s) ENNReal.one_lt_top⟩

lemma isFiniteMeasure_sphereUnif (n : ℕ) : IsFiniteMeasure (sphereUnif n) := by
  unfold sphereUnif
  exact isFiniteMeasure_cond _ _

lemma sphereUnif_univ_le_one (n : ℕ) : sphereUnif n Set.univ ≤ 1 := by
  unfold sphereUnif
  exact cond_univ_le_one _ _

lemma isProbabilityMeasure_seedLaw : IsProbabilityMeasure seedLaw := by
  constructor
  unfold seedLaw
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  simp

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Warm.Reference ====================

section

/-!
# The reference law of Lemma 7.2

Zhou, Suzuki, arXiv:2611.05813, proof of Lemma 7.2 (pp. 61–62): the reference law
`Phat(dΞ, dx0) = L^Ξ(x0) µ_n(dΞ) γ_n(dx0) / M` has the marginal `λ_n = (m/M) γ_n` in `x0`, and given
`x0` the centred coefficients `Ξ + (β_i Φ_{i,p}(x0))` are standard Gaussian (71), (65).

* `lintegral_target_le`: `E_Ξ ∫ Φ dπ^Ξ ≤ Phat(Φ) + √(κ + 2η) + 3η` for measurable `Φ ∈ [0, 1]`.
* `lintegral_ref_eq`: `Phat(Φ) = ∫ ∫ Φ(Xi1 − shift(x), x) dµ_n(Xi1) dλ_n(x)`.
* `lamRef` is a probability measure with `λ_n(R^c) → 0`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Tensor SampQueryLB.Dev.Mass
  SampQueryLB.Dev.Warm OAI.LogConcaveSampling

variable {n : ℕ}

/-- **Comparison of the target with the reference law.** -/
theorem lintegral_target_le (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i)
    (hlam : 0 < lamN c n) (hlam1 : lamN c n ≤ 1 / 2) {Φ : Coef n × Point (dn n) → ℝ≥0∞}
    (hΦ : Measurable Φ) (hΦ1 : ∀ z, Φ z ≤ 1) {η κ' : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hκ : 0 ≤ κ')
    (hG : ENNReal.ofReal (1 - η) * Mmass c n ≤ ∫⁻ Ξ, Zgood c Ξ ∂mu n)
    (hB : ∫⁻ Ξ, Zbad c Ξ ∂mu n ≤ ENNReal.ofReal η * Mmass c n)
    (hS : ∫⁻ Ξ, Zgood c Ξ ^ 2 ∂mu n ≤ ENNReal.ofReal (1 + κ') * Mmass c n ^ 2) :
    ∫⁻ Ξ, ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ∂mu n ≤
      (Mmass c n)⁻¹ * ∫⁻ Ξ, ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n ∂mu n +
        ENNReal.ofReal (Real.sqrt (κ' + 2 * η) + 3 * η) := by
  have := isProbabilityMeasure_mu n
  have := isProbabilityMeasure_gammaN n
  have hT1 := lintegral_adiff_Zmass_le c hlam hη0 hη1 hκ hG hB hS
  have hT2 := lintegral_adiff_wt_le c hn hβ hlam hlam1 hη0 hη1 hG hB
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ≥0∞, M = Mmass c n := ⟨_, rfl⟩
  rw [← hMdef] at hT1 hT2 ⊢
  have hM0 : M ≠ 0 := by
    rw [hMdef]
    exact (lt_of_lt_of_le zero_lt_one (one_le_Mmass c n)).ne'
  have hMt : M ≠ ⊤ := by
    rw [hMdef]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Mmass_le c n)
  -- measurability of the three terms
  have hJ : Measurable fun Ξ : Coef n => ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n := by
    have hF : Measurable fun z : Coef n × Point (dn n) => linW c z * Φ z :=
      (measurable_linW c).mul hΦ
    have h := hF.lintegral_prod_right' (ν := gammaN n)
    exact h
  have hD : Measurable fun Ξ : Coef n =>
      ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n := by
    have hF : Measurable fun z : Coef n × Point (dn n) =>
        adiff (ENNReal.ofReal (wt c z.1 z.2)) (linW c z) :=
      measurable_adiff (measurable_wt_joint c) (measurable_linW c)
    have h := hF.lintegral_prod_right' (ν := gammaN n)
    exact h
  have hpt : ∀ Ξ : Coef n, ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ≤
      M⁻¹ * ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n + adiff 1 (Zmass c Ξ * M⁻¹) +
        M⁻¹ * ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n := by
    intro Ξ
    have hΦΞ : Measurable fun x : Point (dn n) => Φ (Ξ, x) := by
      have h := hΦ.comp (measurable_prodMk_left (x := Ξ) (β := Point (dn n)))
      exact h
    exact lintegral_piHard_le c hlam Ξ hΦΞ (fun x => hΦ1 _) M
  have hsplit : ∫⁻ Ξ, (M⁻¹ * ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n +
      adiff 1 (Zmass c Ξ * M⁻¹) +
      M⁻¹ * ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n) ∂mu n =
      M⁻¹ * ∫⁻ Ξ, ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n ∂mu n +
        ∫⁻ Ξ, adiff 1 (Zmass c Ξ * M⁻¹) ∂mu n +
        M⁻¹ * ∫⁻ Ξ, ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n ∂mu n := by
    rw [lintegral_add_right _ (hD.const_mul _), lintegral_add_left (hJ.const_mul _),
      lintegral_const_mul _ hJ, lintegral_const_mul _ hD]
  have hT2' : M⁻¹ * ∫⁻ Ξ, ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n
      ∂mu n ≤ 2 * ENNReal.ofReal η := by
    calc M⁻¹ * ∫⁻ Ξ, ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n ∂mu n
        ≤ M⁻¹ * (2 * (ENNReal.ofReal η * M)) := mul_le_mul' le_rfl hT2
      _ = 2 * ENNReal.ofReal η * (M⁻¹ * M) := by ring
      _ = 2 * ENNReal.ofReal η := by rw [ENNReal.inv_mul_cancel hM0 hMt, mul_one]
  have hfinal : ENNReal.ofReal (Real.sqrt (κ' + 2 * η)) + ENNReal.ofReal η +
      2 * ENNReal.ofReal η = ENNReal.ofReal (Real.sqrt (κ' + 2 * η) + 3 * η) := by
    have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal η = ENNReal.ofReal (2 * η) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      simp
    rw [e2, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) hη0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc ∫⁻ Ξ, ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ∂mu n
      ≤ ∫⁻ Ξ, (M⁻¹ * ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n +
          adiff 1 (Zmass c Ξ * M⁻¹) +
          M⁻¹ * ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n) ∂mu n :=
        lintegral_mono hpt
    _ = M⁻¹ * ∫⁻ Ξ, ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n ∂mu n +
          ∫⁻ Ξ, adiff 1 (Zmass c Ξ * M⁻¹) ∂mu n +
          M⁻¹ * ∫⁻ Ξ, ∫⁻ x, adiff (ENNReal.ofReal (wt c Ξ x)) (linW c (Ξ, x)) ∂gammaN n ∂mu n :=
        hsplit
    _ ≤ M⁻¹ * ∫⁻ Ξ, ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n ∂mu n +
          (ENNReal.ofReal (Real.sqrt (κ' + 2 * η)) + ENNReal.ofReal η) +
          2 * ENNReal.ofReal η := add_le_add (add_le_add le_rfl hT1) hT2'
    _ = M⁻¹ * ∫⁻ Ξ, ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n ∂mu n +
          ENNReal.ofReal (Real.sqrt (κ' + 2 * η) + 3 * η) := by
        rw [add_assoc, hfinal]

/-! ## The reference initial-point law -/

lemma measurable_mtilt (c : Consts) (n : ℕ) : Measurable (mtilt c n) := by
  have h : mtilt c n = fun x : Point (dn n) =>
      ENNReal.ofReal (Real.exp (‖tiltVec c x‖ ^ 2 / 2)) := funext fun x => mtilt_eq c x
  rw [h]
  exact (Real.continuous_exp.comp
    (((continuous_tiltVec c).norm.pow 2).div_const 2)).measurable.ennreal_ofReal

/-- `λ_n = (m / M) γ_n`. -/
noncomputable def lamRef (c : Consts) (n : ℕ) : Measure (Point (dn n)) :=
  (Mmass c n)⁻¹ • (gammaN n).withDensity (mtilt c n)

lemma isProbabilityMeasure_lamRef (c : Consts) (n : ℕ) : IsProbabilityMeasure (lamRef c n) := by
  constructor
  have hM0 : Mmass c n ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_Mmass c n)).ne'
  have hMt : Mmass c n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Mmass_le c n)
  have hM : ∫⁻ x, mtilt c n x ∂gammaN n = Mmass c n := rfl
  unfold lamRef
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul, hM]
  exact ENNReal.inv_mul_cancel hM0 hMt

lemma lintegral_lamRef (c : Consts) (n : ℕ) (G : Point (dn n) → ℝ≥0∞) :
    ∫⁻ x, G x ∂lamRef c n = (Mmass c n)⁻¹ * ∫⁻ x, mtilt c n x * G x ∂gammaN n := by
  have hlt : ∀ᵐ x ∂gammaN n, mtilt c n x < ⊤ := Filter.Eventually.of_forall fun x => by
    rw [mtilt_eq]
    exact ENNReal.ofReal_lt_top
  unfold lamRef
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_mtilt c n) hlt]
  rfl

/-- **The reference law through the centred coefficients.** -/
theorem lintegral_ref_eq (c : Consts) {Φ : Coef n × Point (dn n) → ℝ≥0∞} (hΦ : Measurable Φ) :
    (Mmass c n)⁻¹ * ∫⁻ Ξ, ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n ∂mu n =
      ∫⁻ x, ∫⁻ Ξt, Φ (Ξt - shift c x, x) ∂mu n ∂lamRef c n := by
  have := isProbabilityMeasure_mu n
  have := isProbabilityMeasure_gammaN n
  have hm : AEMeasurable (Function.uncurry fun (Ξ : Coef n) (x : Point (dn n)) =>
      linW c (Ξ, x) * Φ (Ξ, x)) ((mu n).prod (gammaN n)) := by
    have h := ((measurable_linW (n := n) c).mul hΦ).aemeasurable
      (μ := (mu n).prod (gammaN n))
    exact h
  have hx : ∀ x : Point (dn n), ∫⁻ Ξ, linW c (Ξ, x) * Φ (Ξ, x) ∂mu n =
      mtilt c n x * ∫⁻ Ξt, Φ (Ξt - shift c x, x) ∂mu n := by
    intro x
    have hg : Measurable fun Ξ : Coef n => Φ (Ξ, x) := by
      have h := hΦ.comp (measurable_prodMk_right (y := x) (α := Coef n))
      exact h
    have hCM := lintegral_exp_inner_mul (E := Coef n) (tiltVec c x) hg
    have he : ∀ Ξ : Coef n, linW c (Ξ, x) * Φ (Ξ, x) =
        ENNReal.ofReal (Real.exp (-⟪Ξ, tiltVec c x⟫)) * Φ (Ξ, x) := fun Ξ => by
      rw [linW_eq]
    rw [lintegral_congr he, mtilt_eq, shift_eq_tiltVec]
    exact hCM
  rw [lintegral_lintegral_swap hm, lintegral_congr hx, lintegral_lamRef]

/-! ## The shell under the reference law -/

/-- `λ_n(R^c) ≤ 2 δ₁` when `δ₁ = 2(h+1) e^{-n/1000} ≤ 1/2`. -/
theorem lamRef_shell_compl_le (c : Consts) (hn : 0 < n)
    (hδ : 2 * ((hh n : ℝ) + 1) * Real.exp (-(n : ℝ) / 1000) ≤ 1 / 2) :
    lamRef c n (shell n)ᶜ ≤
      ENNReal.ofReal (2 * (2 * ((hh n : ℝ) + 1) * Real.exp (-(n : ℝ) / 1000))) := by
  have := isProbabilityMeasure_gammaN n
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 2 * ((hh n : ℝ) + 1) * Real.exp (-(n : ℝ) / 1000) := ⟨_, rfl⟩
  rw [← hδdef] at hδ ⊢
  have hδ0 : 0 ≤ δ := by
    rw [hδdef]
    positivity
  obtain ⟨ms, hms⟩ : ∃ ms : ℝ≥0∞, ms = ENNReal.ofReal (Real.exp (msq c n / 2)) := ⟨_, rfl⟩
  have hms0 : ms ≠ 0 := by
    rw [hms]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hmst : ms ≠ ⊤ := by
    rw [hms]
    exact ENNReal.ofReal_ne_top
  have hM0 : Mmass c n ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_Mmass c n)).ne'
  have hMt : Mmass c n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Mmass_le c n)
  have hsh := (measurableSet_shell n).compl
  -- the mass of the complement of the shell
  have h1 : ∫⁻ x in (shell n)ᶜ, mtilt c n x ∂gammaN n ≤ ms * ENNReal.ofReal δ := by
    calc ∫⁻ x in (shell n)ᶜ, mtilt c n x ∂gammaN n
        ≤ ∫⁻ _x in (shell n)ᶜ, ms ∂gammaN n :=
          setLIntegral_mono' hsh fun x _ => by
            rw [hms]
            exact mtilt_le c x
      _ = ms * gammaN n (shell n)ᶜ := setLIntegral_const _ _
      _ ≤ ms * ENNReal.ofReal δ := by
          rw [hδdef]
          exact mul_le_mul' le_rfl (gammaN_shell_compl_le n)
  -- `M ≥ m_* / 2`
  have h2 : ms * ENNReal.ofReal (1 / 2) ≤ Mmass c n := by
    have hge := Mmass_ge c hn
    rw [← hδdef, ← hms] at hge
    refine le_trans (mul_le_mul' le_rfl ?_) hge
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hδ0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h3 : (Mmass c n)⁻¹ * ms ≤ 2 := by
    have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rw [hhalf] at h2
    have h4 : ms ≤ Mmass c n * 2 := by
      calc ms = ms * 2⁻¹ * 2 := by
            rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
        _ ≤ Mmass c n * 2 := mul_le_mul' h2 le_rfl
    calc (Mmass c n)⁻¹ * ms ≤ (Mmass c n)⁻¹ * (Mmass c n * 2) := mul_le_mul' le_rfl h4
      _ = 2 := by rw [← mul_assoc, ENNReal.inv_mul_cancel hM0 hMt, one_mul]
  unfold lamRef
  rw [Measure.smul_apply, withDensity_apply _ hsh, smul_eq_mul]
  calc (Mmass c n)⁻¹ * ∫⁻ x in (shell n)ᶜ, mtilt c n x ∂gammaN n
      ≤ (Mmass c n)⁻¹ * (ms * ENNReal.ofReal δ) := mul_le_mul' le_rfl h1
    _ = (Mmass c n)⁻¹ * ms * ENNReal.ofReal δ := (mul_assoc _ _ _).symm
    _ ≤ 2 * ENNReal.ofReal δ := mul_le_mul' h3 le_rfl
    _ = ENNReal.ofReal (2 * δ) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp

lemma exp_neg_le_two_div_sq {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 2 / t ^ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg ht.le
  rw [Real.exp_neg, inv_eq_one_div]
  have h2 : t ^ 2 / 2 ≤ Real.exp t := by linarith
  have h3 : 1 / Real.exp t ≤ 1 / (t ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) h2
  have e : 1 / (t ^ 2 / 2) = 2 / t ^ 2 := by
    field_simp
  rw [e] at h3
  exact h3

/-- `δ₁ = 2(h+1) e^{-n/1000} ≤ 4·10^6 / n` for large `n`. -/
lemma eventually_shell_err_le : ∀ᶠ n : ℕ in atTop,
    2 * ((hh n : ℝ) + 1) * Real.exp (-(n : ℝ) / 1000) ≤ 4000000 / (n : ℝ) := by
  filter_upwards [eventually_QQ_pow_le 1 (one_pos : (0 : ℝ) < 1), eventually_ge_atTop 1]
    with n hQ hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [pow_one, Real.rpow_one] at hQ
  have hh1 : (hh n : ℝ) + 1 ≤ n := (hh_add_one_le_QQ n).trans hQ
  have he := exp_neg_le_two_div_sq (by positivity : (0 : ℝ) < (n : ℝ) / 1000)
  have e1 : -(n : ℝ) / 1000 = -((n : ℝ) / 1000) := by ring
  have e2 : 2 / ((n : ℝ) / 1000) ^ 2 = 2000000 / (n : ℝ) ^ 2 := by
    field_simp
    ring
  rw [e1]
  rw [e2] at he
  calc 2 * ((hh n : ℝ) + 1) * Real.exp (-((n : ℝ) / 1000))
      ≤ 2 * (n : ℝ) * (2000000 / (n : ℝ) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh1 (by norm_num)) he (Real.exp_pos _).le
          (by positivity)
    _ = 4000000 / (n : ℝ) := by
        field_simp
        ring

/-- **`λ_n(R^c) → 0`.** -/
theorem tendsto_lamRef_shell_compl (c : Consts) :
    Tendsto (fun n : ℕ => lamRef c n (shell n)ᶜ) atTop (nhds 0) := by
  have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (8000000 / (n : ℝ))) atTop (nhds 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (8000000 : ℝ))
    rw [ENNReal.ofReal_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Filter.Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [eventually_shell_err_le, eventually_ge_atTop 8000000] with n hδ hn
  have hnpos : 0 < n := by omega
  have hnR : (8000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hhalf : 4000000 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    linarith
  refine (lamRef_shell_compl_le c hnpos (hδ.trans hhalf)).trans (ENNReal.ofReal_le_ofReal ?_)
  have e : 8000000 / (n : ℝ) = 2 * (4000000 / (n : ℝ)) := by ring
  rw [e]
  linarith

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Warm.Experiment ====================

section

/-!
# The warm experiment and the reference experiment (Lemma 7.2 for fixed constants)

Zhou, Suzuki, arXiv:2611.05813, proof of Lemma 7.2, paragraph *The warm input and the algorithm
run* (p. 62).

With `F = 1_S ∘ outcome` and `Φ(Ξ, x) = ∫ ∫ F dω dσ(v)`:

* `P_w(S) ≤ 3 E_{Ξ ∼ µ_n(·|E_n)} ∫ Φ dπ^Ξ`, since `dν_{Ξ,v}/dπ^Ξ = f/Z^init ≤ 3`;
* conditioning on `E_n` costs at most `2 µ_n(E_n^c)`;
* `E_Ξ ∫ Φ dπ^Ξ ≤ Phat(Φ) + √(κ + 2η) + 3η` (`lintegral_target_le`);
* `Phat(Φ)` is the reference experiment `Pref` with `λ_n = lamRef` (`lintegral_ref_eq`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Tensor SampQueryLB.Dev.Mass
  SampQueryLB.Dev.Warm OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## The initialization is dominated by three times the target -/

lemma fInit_le_one {ϑ : ℝ → ℝ} (hϑ : IsSlabProfile ϑ) (t : ℝ) : fInit ϑ t ≤ 1 := by
  have hb := hϑ.2.2.1 t
  unfold fInit
  linarith [hb.2]

lemma one_third_le' : (1 / 3 : ℝ) ≤ 1 - 1 / Real.sqrt Real.pi := by
  have h1 : (3 / 2 : ℝ) ≤ Real.sqrt Real.pi :=
    (Real.le_sqrt' (by norm_num)).2 (by nlinarith [Real.pi_gt_three])
  have h2 : 1 / Real.sqrt Real.pi ≤ 1 / (3 / 2) := one_div_le_one_div_of_le (by norm_num) h1
  norm_num at h2 ⊢
  linarith

lemma lintegral_nuInit_le (c : Consts) {ϑ : ℝ → ℝ} (hϑ : IsSlabProfile ϑ) (Ξ : Coef n)
    (v : Point n) (hZ : ENNReal.ofReal (1 - 1 / Real.sqrt Real.pi) ≤ Zinit c ϑ Ξ v)
    (G : Point (dn n) → ℝ≥0∞) :
    ∫⁻ x, G x ∂nuInit c ϑ Ξ v ≤ 3 * ∫⁻ x, G x ∂piHard c Ξ := by
  have hgm : Measurable fun x : Point (dn n) => ENNReal.ofReal (fInit ϑ (slabCoord v x)) := by
    have hf : Continuous (fInit ϑ) := by
      unfold fInit
      exact continuous_const.add (continuous_const.mul hϑ.1.continuous)
    have hs : Continuous fun x : Point (dn n) => slabCoord v x := by
      unfold slabCoord
      exact continuous_const.inner (contDiff_blk (lastLvl n)).continuous
    exact (hf.comp hs).measurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂piHard c Ξ, ENNReal.ofReal (fInit ϑ (slabCoord v x)) < ⊤ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hinv : (Zinit c ϑ Ξ v)⁻¹ ≤ 3 := by
    have h1 : ENNReal.ofReal (1 / 3) ≤ Zinit c ϑ Ξ v :=
      (ENNReal.ofReal_le_ofReal one_third_le').trans hZ
    have h2 := ENNReal.inv_le_inv.2 h1
    have e : ((1 : ℝ) / 3)⁻¹ = 3 := by norm_num
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num), e] at h2
    refine h2.trans (le_of_eq ?_)
    simp
  unfold nuInit
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hgm hlt]
  refine mul_le_mul' hinv (lintegral_mono fun x => ?_)
  show ENNReal.ofReal (fInit ϑ (slabCoord v x)) * G x ≤ G x
  calc ENNReal.ofReal (fInit ϑ (slabCoord v x)) * G x ≤ 1 * G x := by
        refine mul_le_mul' ?_ le_rfl
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (fInit_le_one hϑ _)
    _ = G x := one_mul _

/-! ## Conditioning on an event of probability close to one -/

lemma lintegral_cond_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {E : Set α} (hE : MeasurableSet E) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hEc : μ Eᶜ ≤ ENNReal.ofReal ε) {H₁ H₂ : α → ℝ≥0∞} (h12 : ∀ a ∈ E, H₁ a ≤ H₂ a)
    (h2 : ∫⁻ a, H₂ a ∂μ ≤ 1) :
    ∫⁻ a, H₁ a ∂μ[|E] ≤ ∫⁻ a, H₂ a ∂μ + ENNReal.ofReal (2 * ε) := by
  have hEge : ENNReal.ofReal (1 - ε) ≤ μ E := by
    have h := prob_compl_eq_one_sub (μ := μ) hE
    have h3 : μ E = 1 - μ Eᶜ := by
      rw [h, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [h3, ENNReal.ofReal_sub _ hε0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hEc 1
  have hinv : (μ E)⁻¹ ≤ ENNReal.ofReal (1 + 2 * ε) := by
    have h1 := ENNReal.inv_le_inv.2 hEge
    rw [← ENNReal.ofReal_inv_of_pos (by linarith)] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  calc (μ E)⁻¹ * ∫⁻ a in E, H₁ a ∂μ
      ≤ ENNReal.ofReal (1 + 2 * ε) * ∫⁻ a, H₂ a ∂μ :=
        mul_le_mul' hinv ((setLIntegral_mono' hE h12).trans (setLIntegral_le_lintegral _ _))
    _ = ∫⁻ a, H₂ a ∂μ + ENNReal.ofReal (2 * ε) * ∫⁻ a, H₂ a ∂μ := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
    _ ≤ ∫⁻ a, H₂ a ∂μ + ENNReal.ofReal (2 * ε) * 1 := add_le_add le_rfl (mul_le_mul' le_rfl h2)
    _ = ∫⁻ a, H₂ a ∂μ + ENNReal.ofReal (2 * ε) := by rw [mul_one]

/-! ## The two experiments -/

/-- **Lemma 7.2** for fixed constants and one `n`. -/
theorem Pwarm_le (c : Consts) (hn : 0 < n) (hβ : ∀ i, 0 < beta c n i) (hlam : 0 < lamN c n)
    (hlam1 : lamN c n ≤ 1 / 2) {ϑ : ℝ → ℝ} (hϑ : IsSlabProfile ϑ)
    (hZinit : ∀ Ξ ∈ Eadm c n, ∀ v : Point n, ‖v‖ = 1 →
      ENNReal.ofReal (1 - 1 / Real.sqrt Real.pi) ≤ Zinit c ϑ Ξ v)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hEc : mu n (Eadm c n)ᶜ ≤ ENNReal.ofReal ε)
    {η κ' : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hκ : 0 ≤ κ')
    (hG : ENNReal.ofReal (1 - η) * Mmass c n ≤ ∫⁻ Ξ, Zgood c Ξ ∂mu n)
    (hB : ∫⁻ Ξ, Zbad c Ξ ∂mu n ≤ ENNReal.ofReal η * Mmass c n)
    (hS : ∫⁻ Ξ, Zgood c Ξ ^ 2 ∂mu n ≤ ENNReal.ofReal (1 + κ') * Mmass c n ^ 2)
    (q : ℕ) (A : WarmAlgorithm (dn n)) {Sev : Set (Outcome n q)} (hSev : MeasurableSet Sev) :
    Pwarm c ϑ A q Sev ≤ 3 * Pref c (lamRef c n) A q Sev +
      ENNReal.ofReal (3 * (Real.sqrt (κ' + 2 * η) + 3 * η + 2 * ε)) := by
  have hprobμ := isProbabilityMeasure_mu n
  have hprobγ := isProbabilityMeasure_gammaN n
  have hfinσ := isFiniteMeasure_sphereUnif n
  have hprobs := isProbabilityMeasure_seedLaw
  have hproblam := isProbabilityMeasure_lamRef c n
  -- the indicator of the event along the run
  obtain ⟨F, hFdef⟩ : ∃ F : Coef n × Point n × Point (dn n) × ℝ → ℝ≥0∞,
      F = fun z => Sev.indicator 1 (outcome c A q z.1 z.2.1 z.2.2.1 z.2.2.2) := ⟨_, rfl⟩
  have hF : Measurable F := by
    have h1 : Measurable (Sev.indicator (1 : Outcome n q → ℝ≥0∞)) :=
      measurable_one.indicator hSev
    have h := h1.comp (measurable_outcome c A q)
    rw [hFdef]
    exact h
  have hF1 : ∀ z, F z ≤ 1 := fun z => by
    rw [hFdef]
    show Sev.indicator (1 : Outcome n q → ℝ≥0∞) (outcome c A q z.1 z.2.1 z.2.2.1 z.2.2.2) ≤ 1
    by_cases hz : outcome c A q z.1 z.2.1 z.2.2.1 z.2.2.2 ∈ Sev
    · rw [Set.indicator_of_mem hz]
      exact le_rfl
    · rw [Set.indicator_of_notMem hz]
      exact zero_le_one
  -- integrating out the seed
  obtain ⟨Fw, hFwdef⟩ : ∃ Fw : Coef n × Point n × Point (dn n) → ℝ≥0∞,
      Fw = fun p => ∫⁻ w, F (p.1, p.2.1, p.2.2, w) ∂seedLaw := ⟨_, rfl⟩
  have hFw : Measurable Fw := by
    have hre : Measurable fun z : (Coef n × Point n × Point (dn n)) × ℝ =>
        ((z.1.1, z.1.2.1, z.1.2.2, z.2) : Coef n × Point n × Point (dn n) × ℝ) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        (measurable_fst.snd.snd.prodMk measurable_snd))
    have h := (hF.comp hre).lintegral_prod_right' (ν := seedLaw)
    rw [hFwdef]
    exact h
  have hFw1 : ∀ p, Fw p ≤ 1 := fun p => by
    rw [hFwdef]
    calc ∫⁻ w, F (p.1, p.2.1, p.2.2, w) ∂seedLaw ≤ ∫⁻ _w, (1 : ℝ≥0∞) ∂seedLaw :=
          lintegral_mono fun w => hF1 _
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  -- integrating out the hidden direction
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : Coef n × Point (dn n) → ℝ≥0∞,
      Φ = fun z => ∫⁻ v : Metric.sphere (0 : Point n) 1, Fw (z.1, (v : Point n), z.2)
        ∂sphereUnif n := ⟨_, rfl⟩
  have hΦ : Measurable Φ := by
    have hre : Measurable fun z : (Coef n × Point (dn n)) × Metric.sphere (0 : Point n) 1 =>
        ((z.1.1, (z.2 : Point n), z.1.2) : Coef n × Point n × Point (dn n)) :=
      measurable_fst.fst.prodMk ((measurable_subtype_coe.comp measurable_snd).prodMk
        measurable_fst.snd)
    have h := (hFw.comp hre).lintegral_prod_right' (ν := sphereUnif n)
    rw [hΦdef]
    exact h
  have hΦ1 : ∀ z, Φ z ≤ 1 := fun z => by
    rw [hΦdef]
    calc ∫⁻ v : Metric.sphere (0 : Point n) 1, Fw (z.1, (v : Point n), z.2) ∂sphereUnif n
        ≤ ∫⁻ _v : Metric.sphere (0 : Point n) 1, (1 : ℝ≥0∞) ∂sphereUnif n :=
          lintegral_mono fun v => hFw1 _
      _ = sphereUnif n Set.univ := by rw [lintegral_const, one_mul]
      _ ≤ 1 := sphereUnif_univ_le_one n
  -- the reference experiment
  have hPref : Pref c (lamRef c n) A q Sev =
      (Mmass c n)⁻¹ * ∫⁻ Ξ, ∫⁻ x, linW c (Ξ, x) * Φ (Ξ, x) ∂gammaN n ∂mu n := by
    rw [lintegral_ref_eq c hΦ]
    unfold Pref
    refine lintegral_congr fun x => ?_
    have hm : AEMeasurable (Function.uncurry fun (v : Metric.sphere (0 : Point n) 1)
        (Ξt : Coef n) => Fw (Ξt - shift c x, (v : Point n), x))
        ((sphereUnif n).prod (mu n)) := by
      have hre : Measurable fun z : Metric.sphere (0 : Point n) 1 × Coef n =>
          ((z.2 - shift c x, (z.1 : Point n), x) : Coef n × Point n × Point (dn n)) :=
        (measurable_snd.sub_const _).prodMk ((measurable_subtype_coe.comp measurable_fst).prodMk
          measurable_const)
      have h := (hFw.comp hre).aemeasurable (μ := (sphereUnif n).prod (mu n))
      exact h
    have h1 : ∫⁻ v : Metric.sphere (0 : Point n) 1, ∫⁻ Ξt, ∫⁻ w,
        Sev.indicator 1 (outcome c A q (Ξt - shift c x) (v : Point n) x w) ∂seedLaw ∂mu n
          ∂sphereUnif n =
        ∫⁻ v : Metric.sphere (0 : Point n) 1, ∫⁻ Ξt, Fw (Ξt - shift c x, (v : Point n), x)
          ∂mu n ∂sphereUnif n := by
      rw [hFwdef, hFdef]
    rw [h1, lintegral_lintegral_swap hm, hΦdef]
  -- the warm experiment
  have hinner : ∀ Ξ ∈ Eadm c n,
      ∫⁻ v : Metric.sphere (0 : Point n) 1, ∫⁻ x, ∫⁻ w,
        Sev.indicator 1 (outcome c A q Ξ (v : Point n) x w) ∂seedLaw
          ∂nuInit c ϑ Ξ (v : Point n) ∂sphereUnif n ≤
        3 * ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ := by
    intro Ξ hΞ
    have hprobπ := isProbabilityMeasure_piHard c hlam Ξ
    have hv : ∀ v : Metric.sphere (0 : Point n) 1,
        ∫⁻ x, ∫⁻ w, Sev.indicator 1 (outcome c A q Ξ (v : Point n) x w) ∂seedLaw
          ∂nuInit c ϑ Ξ (v : Point n) ≤
        3 * ∫⁻ x, Fw (Ξ, (v : Point n), x) ∂piHard c Ξ := by
      intro v
      have hvn : ‖(v : Point n)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
      have h := lintegral_nuInit_le c hϑ Ξ (v : Point n) (hZinit Ξ hΞ _ hvn)
        (fun x => Fw (Ξ, (v : Point n), x))
      rw [hFwdef, hFdef] at h ⊢
      exact h
    have hm : AEMeasurable (Function.uncurry fun (v : Metric.sphere (0 : Point n) 1)
        (x : Point (dn n)) => Fw (Ξ, (v : Point n), x))
        ((sphereUnif n).prod (piHard c Ξ)) := by
      have hre : Measurable fun z : Metric.sphere (0 : Point n) 1 × Point (dn n) =>
          ((Ξ, (z.1 : Point n), z.2) : Coef n × Point n × Point (dn n)) :=
        measurable_const.prodMk ((measurable_subtype_coe.comp measurable_fst).prodMk
          measurable_snd)
      have h := (hFw.comp hre).aemeasurable (μ := (sphereUnif n).prod (piHard c Ξ))
      exact h
    calc ∫⁻ v : Metric.sphere (0 : Point n) 1, ∫⁻ x, ∫⁻ w,
          Sev.indicator 1 (outcome c A q Ξ (v : Point n) x w) ∂seedLaw
            ∂nuInit c ϑ Ξ (v : Point n) ∂sphereUnif n
        ≤ ∫⁻ v : Metric.sphere (0 : Point n) 1,
            3 * ∫⁻ x, Fw (Ξ, (v : Point n), x) ∂piHard c Ξ ∂sphereUnif n :=
          lintegral_mono hv
      _ = 3 * ∫⁻ v : Metric.sphere (0 : Point n) 1, ∫⁻ x, Fw (Ξ, (v : Point n), x)
            ∂piHard c Ξ ∂sphereUnif n := lintegral_const_mul' _ _ (by norm_num)
      _ = 3 * ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ := by
          rw [lintegral_lintegral_swap hm, hΦdef]
  have hT1 : ∫⁻ Ξ, 3 * ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ∂mu n ≤ 3 := by
    calc ∫⁻ Ξ, 3 * ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ∂mu n ≤ ∫⁻ _Ξ, (3 : ℝ≥0∞) ∂mu n := by
          refine lintegral_mono fun Ξ => ?_
          have hprobπ := isProbabilityMeasure_piHard c hlam Ξ
          calc 3 * ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ≤ 3 * ∫⁻ _x, (1 : ℝ≥0∞) ∂piHard c Ξ :=
                mul_le_mul' le_rfl (lintegral_mono fun x => hΦ1 _)
            _ = 3 := by rw [lintegral_const, measure_univ, mul_one, mul_one]
      _ = 3 := by rw [lintegral_const, measure_univ, mul_one]
  have hcomp := lintegral_target_le c hn hβ hlam hlam1 hΦ hΦ1 hη0 hη1 hκ hG hB hS
  rw [← hPref] at hcomp
  -- conditioning, applied to `H₂ / 3`
  have hX1 : ∫⁻ Ξ, ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ∂mu n ≤ 1 := by
    calc ∫⁻ Ξ, ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ∂mu n ≤ ∫⁻ _Ξ, (1 : ℝ≥0∞) ∂mu n := by
          refine lintegral_mono fun Ξ => ?_
          have hprobπ := isProbabilityMeasure_piHard c hlam Ξ
          calc ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂piHard c Ξ :=
                lintegral_mono fun x => hΦ1 _
            _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  have hinner' : ∀ Ξ ∈ Eadm c n,
      3⁻¹ * ∫⁻ v : Metric.sphere (0 : Point n) 1, ∫⁻ x, ∫⁻ w,
        Sev.indicator 1 (outcome c A q Ξ (v : Point n) x w) ∂seedLaw
          ∂nuInit c ϑ Ξ (v : Point n) ∂sphereUnif n ≤ ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ := by
    intro Ξ hΞ
    calc 3⁻¹ * ∫⁻ v : Metric.sphere (0 : Point n) 1, ∫⁻ x, ∫⁻ w,
          Sev.indicator 1 (outcome c A q Ξ (v : Point n) x w) ∂seedLaw
            ∂nuInit c ϑ Ξ (v : Point n) ∂sphereUnif n
        ≤ 3⁻¹ * (3 * ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ) := mul_le_mul' le_rfl (hinner Ξ hΞ)
      _ = ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hcond := lintegral_cond_le (mu n) (measurableSet_Eadm c n) hε0 hε hEc hinner' hX1
  rw [lintegral_const_mul' _ _ (by norm_num)] at hcond
  have hPw : Pwarm c ϑ A q Sev = ∫⁻ Ξ, ∫⁻ v : Metric.sphere (0 : Point n) 1, ∫⁻ x, ∫⁻ w,
      Sev.indicator 1 (outcome c A q Ξ (v : Point n) x w) ∂seedLaw
        ∂nuInit c ϑ Ξ (v : Point n) ∂sphereUnif n ∂(mu n)[|Eadm c n] := rfl
  rw [← hPw] at hcond
  -- assemble
  have h3 : Pwarm c ϑ A q Sev ≤ 3 * (∫⁻ Ξ, ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ∂mu n +
      ENNReal.ofReal (2 * ε)) := by
    calc Pwarm c ϑ A q Sev = 3 * (3⁻¹ * Pwarm c ϑ A q Sev) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 3 * (∫⁻ Ξ, ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ∂mu n + ENNReal.ofReal (2 * ε)) :=
          mul_le_mul' le_rfl hcond
  have e3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  calc Pwarm c ϑ A q Sev
      ≤ 3 * (∫⁻ Ξ, ∫⁻ x, Φ (Ξ, x) ∂piHard c Ξ ∂mu n + ENNReal.ofReal (2 * ε)) := h3
    _ ≤ 3 * (Pref c (lamRef c n) A q Sev +
          ENNReal.ofReal (Real.sqrt (κ' + 2 * η) + 3 * η) + ENNReal.ofReal (2 * ε)) :=
        mul_le_mul' le_rfl (add_le_add hcomp le_rfl)
    _ = 3 * Pref c (lamRef c n) A q Sev +
          ENNReal.ofReal (3 * (Real.sqrt (κ' + 2 * η) + 3 * η + 2 * ε)) := by
        rw [add_assoc, mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        nth_rewrite 1 [e3]
        rw [← ENNReal.ofReal_mul (by norm_num)]

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Chosen ====================

section

/-!
# Combining statements that hold for chosen constants

`ForChosenConstants P` says that `P` holds for all sufficiently extreme absolute constants
`C_f`, `C_g`, `η_*`, `λ_*`, in the order of the proof of Proposition 4.2 of Zhou, Suzuki,
arXiv:2611.05813. Such statements are closed under conjunction, and under implications that may
use the standing bounds `C_f > 0`, `C_g ≥ 1`, `0 < η_* ≤ 1`, `0 < λ_* ≤ 1/2`.
-/

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

/-- `ForChosenConstants` is monotone, with the standing bounds on the constants available. -/
lemma forChosenConstants_mono {P Q : Consts → Prop}
    (h : ∀ c : Consts, 0 < c.Cf → 1 ≤ c.Cg → 0 < c.eta → c.eta ≤ 1 → 0 < c.lam →
      c.lam ≤ 1 / 2 → P c → Q c)
    (hP : ForChosenConstants P) : ForChosenConstants Q := by
  obtain ⟨Cf0, hCf⟩ := hP
  refine ⟨Cf0, fun Cf hCf0 hCf1 => ?_⟩
  obtain ⟨Cg0, hCg⟩ := hCf Cf hCf0 hCf1
  refine ⟨Cg0, fun Cg hCg1 hCg0 => ?_⟩
  obtain ⟨eta0, heta0, lam0, hlam0, hall⟩ := hCg Cg hCg1 hCg0
  refine ⟨eta0, heta0, lam0, hlam0, fun eta lam h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  exact h ⟨Cf, Cg, eta, lam⟩ hCf0 hCg1 h1 h2 h4 h5 (hall eta lam h1 h2 h3 h4 h5 h6 h7)

/-- `ForChosenConstants` is closed under conjunction. -/
lemma forChosenConstants_and {P Q : Consts → Prop} (hP : ForChosenConstants P)
    (hQ : ForChosenConstants Q) : ForChosenConstants fun c => P c ∧ Q c := by
  obtain ⟨CfP, hP⟩ := hP
  obtain ⟨CfQ, hQ⟩ := hQ
  refine ⟨max CfP CfQ, fun Cf hCf0 hCf => ?_⟩
  obtain ⟨CgP, hP⟩ := hP Cf hCf0 (le_trans (le_max_left _ _) hCf)
  obtain ⟨CgQ, hQ⟩ := hQ Cf hCf0 (le_trans (le_max_right _ _) hCf)
  refine ⟨max CgP CgQ, fun Cg hCg1 hCg => ?_⟩
  obtain ⟨eP, heP, lP, hlP, hP⟩ := hP Cg hCg1 (le_trans (le_max_left _ _) hCg)
  obtain ⟨eQ, heQ, lQ, hlQ, hQ⟩ := hQ Cg hCg1 (le_trans (le_max_right _ _) hCg)
  refine ⟨min eP eQ, lt_min heP heQ, min lP lQ, lt_min hlP hlQ,
    fun eta lam h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  exact ⟨hP eta lam h1 h2 (le_trans h3 (min_le_left _ _)) h4 h5 (le_trans h6 (min_le_left _ _)) h7,
    hQ eta lam h1 h2 (le_trans h3 (min_le_right _ _)) h4 h5 (le_trans h6 (min_le_right _ _)) h7⟩

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Lemma72 ====================

section

/-!
# Lemma 7.2: Gaussian comparison

Zhou, Suzuki, arXiv:2611.05813, Lemma 7.2 (p. 57), proof in §7.3 (pp. 61–62).

The reference law is `λ_n = (m/M) γ_n` (`lamRef`). The comparison for fixed constants and one `n`
is `Pwarm_le` (`Warm/Experiment.lean`); its inputs are Proposition 4.2 (1), Lemma 6.2, Lemma 6.3
and Lemma 7.1 (the normalizer `Z^init ≥ 1 − 1/√π`), which are imported. The error
`3 (√(C/n + 2η_n) + 3η_n + 2 µ_n(E_n^c))` is at most `3 (√(C+1) + 10) n^{-1/2}` for large `n`.
-/

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Gate SampQueryLB.Dev.Mass SampQueryLB.Dev.Warm

/-- The bound of Proposition 4.2 (1) is at most `4/n` for large `n`. -/
lemma eventually_adm_err_le : ∀ᶠ n : ℕ in atTop,
    2 * ((hh n : ℝ) + 1) * PP n * Real.exp (-(n : ℝ)) ≤ 4 / (n : ℝ) := by
  filter_upwards [eventually_QQ_pow_le 65 (one_pos : (0 : ℝ) < 1), eventually_ge_atTop 1]
    with n hQ hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.rpow_one] at hQ
  have hQ2 := QQ_two_le n
  have hpoly : ((hh n : ℝ) + 1) * PP n ≤ n := by
    rw [PP_cast]
    calc ((hh n : ℝ) + 1) * (QQ n : ℝ) ^ 64 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 :=
          mul_le_mul_of_nonneg_right (hh_add_one_le_QQ n) (by positivity)
      _ = (QQ n : ℝ) ^ 65 := by ring
      _ ≤ n := hQ
  have he := exp_neg_le_two_div_sq hn0
  calc 2 * ((hh n : ℝ) + 1) * PP n * Real.exp (-(n : ℝ))
      = 2 * (((hh n : ℝ) + 1) * PP n) * Real.exp (-(n : ℝ)) := by ring
    _ ≤ 2 * (n : ℝ) * (2 / (n : ℝ) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by norm_num)) he (Real.exp_pos _).le
          (by positivity)
    _ = 4 / (n : ℝ) := by
        field_simp
        ring

/-- The arithmetic of the error term. -/
lemma err_arith {N C η ε : ℝ} (hN : 16 ≤ N) (hC : 0 < C) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (2 * N))
    (hε : ε ≤ 4 / N) :
    3 * (Real.sqrt (C / N + 2 * η) + 3 * η + 2 * ε) ≤
      3 * (Real.sqrt (C + 1) + 10) * N ^ (-(1 / 2 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt N := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.2 hN0
  have hss : s * s = N := by
    rw [hs]
    exact Real.mul_self_sqrt hN0.le
  have hs1 : 1 ≤ s := by
    rw [hs]
    exact Real.one_le_sqrt.2 (by linarith)
  have hpow : N ^ (-(1 / 2 : ℝ)) = 1 / s := by
    rw [Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow, ← hs, one_div]
  have hNinv : 1 / N ≤ 1 / s := by
    refine one_div_le_one_div_of_le hs0 ?_
    nlinarith
  have h1 : Real.sqrt (C / N + 2 * η) ≤ Real.sqrt (C + 1) / s := by
    have e1 : C / N + 2 * η ≤ (C + 1) / N := by
      have e2 : (C + 1) / N = C / N + 1 / N := by ring
      have e3 : 1 / (2 * N) = 1 / N / 2 := by
        field_simp
      rw [e2]
      rw [e3] at hη
      linarith
    calc Real.sqrt (C / N + 2 * η) ≤ Real.sqrt ((C + 1) / N) := Real.sqrt_le_sqrt e1
      _ = Real.sqrt (C + 1) / s := by rw [Real.sqrt_div (by linarith), hs]
  have h2 : 3 * η ≤ 2 * (1 / s) := by
    have e3 : 1 / (2 * N) = 1 / N / 2 := by
      field_simp
    rw [e3] at hη
    linarith
  have h3 : 2 * ε ≤ 8 * (1 / s) := by
    have e4 : 4 / N = 4 * (1 / N) := by ring
    rw [e4] at hε
    linarith
  rw [hpow]
  have e5 : 3 * (Real.sqrt (C + 1) + 10) * (1 / s) =
      3 * (Real.sqrt (C + 1) / s + 2 * (1 / s) + 8 * (1 / s)) := by ring
  rw [e5]
  linarith

/-- **Lemma 7.2.** -/
theorem lemma_7_2_main :
    ∀ ϑ : ℝ → ℝ, IsSlabProfile ϑ →
      ForChosenConstants fun c => ∃ C : ℝ, 0 < C ∧
        ∃ lam : (n : ℕ) → Measure (Point (dn n)), (∀ n, IsProbabilityMeasure (lam n)) ∧
          Tendsto (fun n => lam n (shell n)ᶜ) atTop (nhds 0) ∧
          ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ (q : ℕ) (A : WarmAlgorithm (dn n)),
            (∀ (Ξ : Coef n) (x : Point (dn n)) (w : ℝ), A.numQueries (Vhard c Ξ) x w ≤ q) →
            ∀ Sev : Set (Outcome n q), MeasurableSet Sev →
              Pwarm c ϑ A q Sev ≤
                3 * Pref c (lam n) A q Sev + ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro ϑ hϑ
  have hall := forChosenConstants_and
    (forChosenConstants_and
      (forChosenConstants_and SampQueryLB.WarmSLC.proposition_4_2 SampQueryLB.WarmSLC.lemma_6_2)
      SampQueryLB.WarmSLC.lemma_6_3)
    (SampQueryLB.WarmSLC.lemma_7_1 ϑ hϑ)
  refine forChosenConstants_mono (fun c _ hCg hη hη1 hlam hlam1 hP => ?_) hall
  obtain ⟨⟨⟨h42, h62⟩, h63⟩, h71⟩ := hP
  obtain ⟨⟨n42, h42⟩, _, _⟩ := h42
  obtain ⟨n62, h62⟩ := h62
  obtain ⟨C63, hC63, n63, h63⟩ := h63
  obtain ⟨n71, h71⟩ := h71
  obtain ⟨nE, hnE⟩ := eventually_atTop.1 eventually_adm_err_le
  refine ⟨3 * (Real.sqrt (C63 + 1) + 10), by positivity, fun n => lamRef c n,
    fun n => isProbabilityMeasure_lamRef c n, tendsto_lamRef_shell_compl c,
    max (max (max n42 n62) (max n63 n71)) (max nE 16), fun n hn q A _ Sev hSev => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨⟨hn42, hn62⟩, hn63, hn71⟩, hnE', hn16⟩ := hn
  have hnpos : 0 < n := by omega
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have hβ : ∀ i, 0 < beta c n i := fun i => beta_pos c hCg hη hlam n i
  have hlamN : 0 < lamN c n := Prop42.lamN_pos c hlam n
  have hlamN1 : lamN c n ≤ 1 / 2 := Prop42.lamN_le_half c hlam1 n
  have hE := (h42 n hn42).1
  obtain ⟨η, hη0, hηs, _, hG, hB⟩ := h62 n hn62
  have hS := h63 n hn63
  have hZinit : ∀ Ξ ∈ Eadm c n, ∀ v : Point n, ‖v‖ = 1 →
      ENNReal.ofReal (1 - 1 / Real.sqrt Real.pi) ≤ Zinit c ϑ Ξ v := fun Ξ hΞ v hv =>
    (h71 n hn71 Ξ hΞ v hv).2.2.2.1
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 2 * ((hh n : ℝ) + 1) * PP n * Real.exp (-(n : ℝ)) :=
    ⟨_, rfl⟩
  have hε4 : ε ≤ 4 / (n : ℝ) := by
    rw [hεdef]
    exact hnE n hnE'
  have hε0 : 0 ≤ ε := by
    rw [hεdef]
    positivity
  have hεhalf : ε ≤ 1 / 2 := by
    refine hε4.trans ?_
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    linarith
  rw [← hεdef] at hE
  have hη2 : η ≤ 1 / (2 * (n : ℝ)) := hηs.trans (exp_neg_rpow_le hnR)
  have hη1' : η ≤ 1 := by
    refine hη2.trans ?_
    rw [div_le_one (by positivity)]
    linarith
  have hκ : 0 ≤ C63 / (n : ℝ) := by positivity
  have hmain := Pwarm_le c hnpos hβ hlamN hlamN1 hϑ hZinit hε0 hεhalf hE hη0 hη1' hκ hG hB hS
    q A hSev
  refine hmain.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  exact err_arith hnR hC63 hη0 hη2 hε4

end SampQueryLB.Dev

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
open SampQueryLB.WarmSLC

theorem solution :
    ∀ ϑ : ℝ → ℝ, IsSlabProfile ϑ →
      ForChosenConstants fun c => ∃ C : ℝ, 0 < C ∧
        ∃ lam : (n : ℕ) → Measure (Point (dn n)), (∀ n, IsProbabilityMeasure (lam n)) ∧
          Tendsto (fun n => lam n (shell n)ᶜ) atTop (nhds 0) ∧
          ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ (q : ℕ) (A : WarmAlgorithm (dn n)),
            (∀ (Ξ : Coef n) (x : Point (dn n)) (w : ℝ), A.numQueries (Vhard c Ξ) x w ≤ q) →
            ∀ Sev : Set (Outcome n q), MeasurableSet Sev →
              Pwarm c ϑ A q Sev ≤
                3 * Pref c (lam n) A q Sev + ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
  SampQueryLB.Dev.lemma_7_2_main

end
