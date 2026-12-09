-- Prove2me | solution 1 for Noba2021.Bridges.boundedUniformGridErrorVanishes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:28:35.023251+00:00
-- url     : https://prove2.me/submissions/0815a5ac-2ea4-4b72-b18d-d46cbeefcee0

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (T : ℝ) (hT : 0<T) (B : ℝ → ℝ)
    (hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0)) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*δ n*B (δ n)) atTop (𝓝 0) := by
  dsimp only
  let δ (n : ℕ) := T/((n:ℝ)+1)
  have ht : Tendsto δ atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun n => div_pos hT (by positivity))⟩
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
    simpa [δ,div_eq_mul_inv,mul_assoc] using H
  have h := (hB.comp ht).const_mul T
  have hEq (n : ℕ) : ((n:ℝ)+1)*δ n=T := by
    have hp : (0:ℝ)<(n:ℝ)+1 := by positivity
    unfold δ
    field_simp [hp.ne']
  change Tendsto (fun n : ℕ => ((n:ℝ)+1)*δ n*B (δ n)) atTop (𝓝 0)
  simpa only [hEq,mul_zero,Function.comp_def] using h
