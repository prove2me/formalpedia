-- Prove2me | solution 1 for FiniteEnergyPlane.gradNorm_comp_of_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T15:36:47.184156+00:00
-- url     : https://prove2.me/submissions/a3d996ed-9db9-4a7b-b0c2-c450158988f3

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.Complex.RealDeriv



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Precomposing an `ℝ`-linear map on `ℂ` with multiplication by `c` scales its norm by `‖c‖`. -/
theorem bpg_opNorm_comp_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℂ →L[ℝ] F) (M : ℂ →L[ℝ] ℂ) (c : ℂ) (hM : ∀ z, M z = z * c) :
    ‖L.comp M‖ = ‖c‖ * ‖L‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    rw [ContinuousLinearMap.comp_apply, hM]
    calc ‖L (z * c)‖ ≤ ‖L‖ * ‖z * c‖ := L.le_opNorm _
      _ = ‖c‖ * ‖L‖ * ‖z‖ := by rw [norm_mul]; ring
  · rcases eq_or_ne c 0 with hc | hc
    · simp [hc]
    · have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
      rw [← le_div_iff₀' hcn]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      have hy : L y = (L.comp M) (y / c) := by
        rw [ContinuousLinearMap.comp_apply, hM, div_mul_cancel₀ y hc]
      rw [hy]
      calc ‖(L.comp M) (y / c)‖ ≤ ‖L.comp M‖ * ‖y / c‖ := (L.comp M).le_opNorm _
        _ = ‖L.comp M‖ / ‖c‖ * ‖y‖ := by rw [norm_div]; ring

/-- The `ℝ`-invariant gradient norm under a holomorphic change of variables. -/
theorem gradNorm_comp_of_differentiableAt_aux {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (f : ℂ → ℂ)
    (w : ℂ) (hf : DifferentiableAt ℂ f w)
    (ha : DifferentiableAt ℝ (fun y => aCoord H (u y)) (f w))
    (hp : DifferentiableAt ℝ (fun y => proj H (u y)) (f w)) :
    gradNorm H (fun z => u (f z)) w = ‖deriv f w‖ * gradNorm H u (f w) := by
  set M : ℂ →L[ℝ] ℂ :=
    deriv f w • (1 : ℂ →L[ℝ] ℂ) with hMdef
  have hM : ∀ z, M z = z * deriv f w := fun z => by simp [hMdef, smul_eq_mul, mul_comm]
  have hfR : HasFDerivAt f M w := hf.hasDerivAt.complexToReal_fderiv
  have hA : fderiv ℝ (fun z => aCoord H (u (f z))) w =
      (fderiv ℝ (fun y => aCoord H (u y)) (f w)).comp M :=
    (ha.hasFDerivAt.comp w hfR).fderiv
  have hP : fderiv ℝ (fun z => proj H (u (f z))) w =
      (fderiv ℝ (fun y => proj H (u y)) (f w)).comp M :=
    (hp.hasFDerivAt.comp w hfR).fderiv
  simp only [gradNorm]
  rw [hA, hP, bpg_opNorm_comp_mul _ M _ hM, bpg_opNorm_comp_mul _ M _ hM]
  ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (f : ℂ → ℂ)
    (w : ℂ) (hf : DifferentiableAt ℂ f w)
    (ha : DifferentiableAt ℝ (fun y => aCoord H (u y)) (f w))
    (hp : DifferentiableAt ℝ (fun y => proj H (u y)) (f w)) :
    gradNorm H (fun z => u (f z)) w = ‖deriv f w‖ * gradNorm H u (f w) :=
  gradNorm_comp_of_differentiableAt_aux H u f w hf ha hp
