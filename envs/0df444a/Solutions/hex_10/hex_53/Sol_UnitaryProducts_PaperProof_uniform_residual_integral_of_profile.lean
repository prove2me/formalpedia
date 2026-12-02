-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_residual_integral_of_profile
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:06:27.625041+00:00
-- url     : https://prove2.me/submissions/42384db8-86ec-479a-b7ca-fc3e4b756148

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_2b.hex_50.Thm_UnitaryProducts_PaperProof_uniform_residual_profile_integral
public import Theorems.hex_8b.hex_ad.Thm_UnitaryProducts_PaperProof_uniform_residual_step_of_profile
public import Theorems.hex_e6.hex_97.Thm_UnitaryProducts_PaperProof_uniform_clock_profile_integral
public import Theorems.hex_9e.hex_46.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_switches_countable
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T : ℝ} {N : ℕ} (hN : 0 < N)
    (R : ℝ → 𝕄) (hmR : AEStronglyMeasurable R (volume.restrict (Icc (0 : ℝ) 1)))
    (L M c₀ : ℝ)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1,
      (N : ℝ) * s + 1 / 2 ≠ (clock (N * s) : ℝ) →
      ‖R s‖ ≤ T / (N : ℝ) ^ 2 *
        (M * ((N : ℝ) * s - clock (N * s)) ^ 2 / 2 +
          |(N : ℝ) * s - clock (N * s)| *
            (c₀ + ((N : ℝ) * s - clock (N * s)) ^ 2 / 2) * (T / N) * L ^ 2)) :
    IntervalIntegrable R volume 0 1 ∧
    IntervalIntegrable (fun s ↦ ‖R s‖) volume 0 1 ∧
    (∫ s in (0:ℝ)..1, ‖R s‖) ≤
      T/(N:ℝ)^2 * (M/24+(c₀/4+1/64)*(T/N)*L^2) := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hi (j : ℕ) (hj : j < N) : IntervalIntegrable R volume
      ((j:ℝ)/N) (((j+1:ℕ):ℝ)/N) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (uniform_residual_step_of_profile hj R hmR L M c₀ hp).1
  have hiR := IntervalIntegrable.trans_iterate (a := fun j : ℕ ↦ (j:ℝ)/N) hi
  simp only [Nat.cast_zero, zero_div, div_self hn] at hiR
  refine ⟨hiR, hiR.norm, ?_⟩
  let f := fun u : ℝ ↦ M*u^2/2 + |u| * (c₀+u^2/2)*((T/N)*L^2)
  have hf : Continuous f := by fun_prop
  have hcells := uniform_clock_profile_integral hN hf
  have hbound : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖R s‖ ≤ T/(N:ℝ)^2 * f ((N : ℝ)*s-clock (N*s)) := by
    have hreg := (clock_switches_countable N).ae_notMem volume
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hreg] with s hs hreg
    exact (hp s hs hreg).trans_eq (by dsimp only [f]; ring)
  have hmono := intervalIntegral.integral_mono_ae_restrict zero_le_one hiR.norm
    (hcells.1.const_mul (T/(N:ℝ)^2)) hbound
  rw [intervalIntegral.integral_const_mul, hcells.2,
    uniform_residual_profile_integral M c₀ ((T/N)*L^2)] at hmono
  simpa only [mul_assoc] using hmono
end UnitaryProducts.PaperProof
