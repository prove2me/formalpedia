-- Prove2me | solution 1 for You2015.Asymp.Lib.sampling_error_pathwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:44:21.667728+00:00
-- url     : https://prove2.me/submissions/2a0f1b4f-fd15-44a8-b00b-faeff1f57a9e

import Mathlib
import Definitions.hex_3b.hex_bb.Def_You2015_Asymp_Lib_Base

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open You2015.Shared You2015.Asymp

namespace You2015.Asymp.Lib
theorem sep_delta_le (τ t : ℝ≥0) (hτ : 0 < τ) : delta τ t ≤ t := by
  unfold delta
  have h := Nat.floor_le (a := t / τ) (by positivity)
  calc (⌊t / τ⌋₊ : ℝ≥0) * τ ≤ t / τ * τ := by gcongr
    _ = t := div_mul_cancel₀ t hτ.ne'

theorem sep_sub_delta_le (τ t : ℝ≥0) (hτ : 0 < τ) : (t : ℝ) - delta τ t ≤ τ := by
  unfold delta
  have h := Nat.lt_floor_add_one (t / τ)
  have h' : (t : ℝ) / τ < ⌊t / τ⌋₊ + 1 := by exact_mod_cast h
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  rw [div_lt_iff₀ hτ'] at h'
  push_cast
  nlinarith

/-- Cauchy–Schwarz in `ℝ≥0∞`: `(∫⁻_S f)² ≤ vol(S) ∫⁻_S f²`. -/
theorem sep_sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) : (∫⁻ a, f a ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ a, f a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two
    hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 : (∫⁻ a, f a ∂μ) ^ (2 : ℝ) ≤
      ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (μ Set.univ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow h (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    at h2
  norm_num at h2
  rw [mul_comm]
  exact h2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem sep_x_eq_martC {Ω : Type*} [MeasurableSpace Ω] {n m N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N} {P : Measure Ω} {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (t : ℝ≥0) :
    x t ω = x₀ + (∫ s in Set.Icc (0 : ℝ) t, drift S f u τ x s.toNNReal ω)
      + martC S f u τ x₀ x t ω := by
  unfold martC; simp only [hω, if_true]; abel

end You2015.Asymp.Lib

open You2015.Asymp.Lib

theorem solution {Ω : Type*} [MeasurableSpace Ω] {n m N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0} (hτ : 0 < τ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (t : ℝ≥0) :
    ‖x t ω - x (delta τ t) ω‖ₑ ^ 2 ≤
      2 * ((τ : ℝ≥0∞) * ∫⁻ s in Set.Icc (delta τ t : ℝ) t, ‖drift S f u τ x s.toNNReal ω‖ₑ ^ 2)
      + 2 * ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x (delta τ t) ω‖ₑ ^ 2 := by
  set d := delta τ t with hd
  have hdt : d ≤ t := sep_delta_le τ t hτ
  have hdt' : (d : ℝ) ≤ t := by exact_mod_cast hdt
  set F : ℝ → EuclideanSpace ℝ (Fin n) := fun s => drift S f u τ x s.toNNReal ω with hF
  have hint : IntegrableOn F (Set.Icc 0 (t : ℝ)) := hω.2 t
  have hsplit : (∫ s in Set.Icc (0 : ℝ) t, F s) =
      (∫ s in Set.Icc (0 : ℝ) d, F s) + ∫ s in Set.Ioc (d : ℝ) t, F s := by
    rw [← setIntegral_union (Set.disjoint_left.2 fun a h1 h2 => by
        simp only [Set.mem_Icc, Set.mem_Ioc] at h1 h2; linarith) measurableSet_Ioc
      (hint.mono_set (Set.Icc_subset_Icc le_rfl hdt')) (hint.mono_set (fun a ha => ⟨by
        have := ha.1; have : (0 : ℝ) ≤ d := d.2; linarith, ha.2⟩))]
    rw [Set.Icc_union_Ioc_eq_Icc (NNReal.coe_nonneg d) hdt']
  have hx1 := You2015.Asymp.Lib.sep_x_eq_martC (x₀ := x₀) hω t
  have hx2 := You2015.Asymp.Lib.sep_x_eq_martC (x₀ := x₀) hω d
  have hdiff : x t ω - x d ω = (∫ s in Set.Ioc (d : ℝ) t, F s)
      + (martC S f u τ x₀ x t ω - martC S f u τ x₀ x d ω) := by
    rw [hx1, hx2, hsplit]; abel
  rw [hdiff]
  -- ‖a + b‖ₑ² ≤ 2‖a‖ₑ² + 2‖b‖ₑ²
  have htri : ‖(∫ s in Set.Ioc (d : ℝ) t, F s)
      + (martC S f u τ x₀ x t ω - martC S f u τ x₀ x d ω)‖ₑ ^ 2 ≤
      2 * ‖∫ s in Set.Ioc (d : ℝ) t, F s‖ₑ ^ 2
        + 2 * ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x d ω‖ₑ ^ 2 := by
    set a := ‖∫ s in Set.Ioc (d : ℝ) t, F s‖ₑ
    set b := ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x d ω‖ₑ
    calc _ ≤ (a + b) ^ 2 := by gcongr; exact enorm_add_le _ _
      _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
        have e : ∀ c : ℝ≥0∞, c ^ (2 : ℝ) = c ^ 2 := fun c => by
          rw [← ENNReal.rpow_natCast]; norm_num
        rw [e, e, e] at h
        norm_num at h
        rw [mul_add] at h
        exact h
  refine htri.trans ?_
  gcongr ?_ + _
  gcongr
  -- Cauchy–Schwarz on the drift
  have hae : AEMeasurable (fun s => ‖F s‖ₑ) (volume.restrict (Set.Ioc (d : ℝ) t)) :=
    (hint.mono_set (fun a ha => ⟨d.2.trans ha.1.le, ha.2⟩)).1.enorm
  have hcs := sep_sq_lintegral_le (volume.restrict (Set.Ioc (d : ℝ) t)) hae
  rw [Measure.restrict_apply_univ, Real.volume_Ioc] at hcs
  calc ‖∫ s in Set.Ioc (d : ℝ) t, F s‖ₑ ^ 2 ≤ (∫⁻ s in Set.Ioc (d : ℝ) t, ‖F s‖ₑ) ^ 2 := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ ≤ ENNReal.ofReal (t - d) * ∫⁻ s in Set.Ioc (d : ℝ) t, ‖F s‖ₑ ^ 2 := hcs
    _ ≤ (τ : ℝ≥0∞) * ∫⁻ s in Set.Icc (d : ℝ) t, ‖F s‖ₑ ^ 2 := by
        gcongr
        · rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (sep_sub_delta_le τ t hτ)
        · exact Set.Ioc_subset_Icc_self

