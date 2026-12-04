-- Prove2me | solution 1 for MeanVarASD.AFSD.upper_bound_B
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:04:30.249152+00:00
-- url     : https://prove2.me/submissions/5366d4a7-9f62-435d-bb4b-db5769dd2554

import Mathlib
import Definitions.hex_d9.hex_63.Def_MeanVarASD_AFSD_Defs

open MeanVarASD.AFSD MeasureTheory ProbabilityTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) (γ δ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Integrable (fun ω => uU γ δ (X ω)) P ∧
      ∫ ω, uU γ δ (X ω) ∂P ≤ Bval γ δ (∫ ω, X ω ∂P) (Real.sqrt (variance X P)) := by
  have hXi : Integrable X P := hX.integrable one_le_two
  have hY : MemLp (fun ω => X ω - δ) 2 P := hX.sub (memLp_const δ)
  have hYi : Integrable (fun ω => X ω - δ) P := hXi.sub (integrable_const δ)
  have hZ : MemLp (fun ω => |X ω - δ|) 2 P := hY.abs
  have hZi : Integrable (fun ω => |X ω - δ|) P := hYi.abs
  have hmax : ∀ ω, max (X ω - δ) 0 = ((X ω - δ) + |X ω - δ|) / 2 := by
    intro ω; rcases le_total 0 (X ω - δ) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  have hu : ∀ ω, uU γ δ (X ω) = (γ + (1 - γ) / 2) * (X ω - δ) + ((1 - γ) / 2) * |X ω - δ| := by
    intro ω; unfold uU; rw [hmax]; ring
  have hint : Integrable (fun ω => uU γ δ (X ω)) P := by
    simp_rw [hu]; exact (hYi.const_mul _).add (hZi.const_mul _)
  refine ⟨hint, ?_⟩
  set μ := ∫ ω, X ω ∂P
  have hEY : ∫ ω, (X ω - δ) ∂P = μ - δ := by
    rw [integral_sub hXi (integrable_const δ)]; simp [μ]
  -- (E|Y|)² ≤ E[Y²] = Var X + (μ - δ)²
  have hvZ := variance_nonneg (fun ω => |X ω - δ|) P
  rw [variance_eq_sub hZ] at hvZ
  have hvY : variance (fun ω => X ω - δ) P = variance X P := by
    exact variance_sub_const hX.aestronglyMeasurable δ
  rw [variance_eq_sub hY] at hvY
  have hsq : (fun ω => |X ω - δ|) ^ 2 = (fun ω => X ω - δ) ^ 2 := by
    funext ω; simp [sq_abs]
  rw [hsq] at hvZ
  have hEZ : ∫ ω, |X ω - δ| ∂P ≤ Real.sqrt (variance X P + (μ - δ) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have : (P[fun ω => X ω - δ]) = μ - δ := hEY
    rw [this] at hvY
    simp only [Pi.pow_apply] at hvZ hvY ⊢
    linarith
  have hE : ∫ ω, uU γ δ (X ω) ∂P
      = (γ + (1 - γ) / 2) * (μ - δ) + ((1 - γ) / 2) * ∫ ω, |X ω - δ| ∂P := by
    simp_rw [hu]
    rw [integral_add (hYi.const_mul _) (hZi.const_mul _), integral_const_mul, integral_const_mul,
      hEY]
  rw [hE]
  unfold Bval
  rw [Real.sq_sqrt (variance_nonneg X P)]
  have h1 : 0 ≤ (1 - γ) / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hEZ h1]
