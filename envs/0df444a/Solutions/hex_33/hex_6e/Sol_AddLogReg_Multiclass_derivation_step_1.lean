-- Prove2me | solution 1 for AddLogReg.Multiclass.derivation_step_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:11:56.565643+00:00
-- url     : https://prove2.me/submissions/7fc0fb15-a8a4-4289-aa41-f2585394c4c8

import Theorems.hex_99.hex_e8.Thm_AddLogReg_Multiclass_result_6

open MeasureTheory ProbabilityTheory AddLogReg.Multiclass

theorem solution {J : ℕ} [NeZero J] {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Fin J)) [IsProbabilityMeasure ν] (F : X → Fin J → ℝ) (x : X) (b : Fin J) :
    (∀ g : Fin J → ℝ, baseLogLik ν F x b g =
        ∑ j ∈ Finset.univ.erase b, (∫ y, ystar y j ∂(ν.condKernel x)) * (F x j - F x b + g j) -
          Real.log (1 + ∑ k ∈ Finset.univ.erase b, Real.exp (F x k - F x b + g k))) ∧
      (∀ j, j ≠ b → HasDerivAt (fun t : ℝ => baseLogLik ν F x b (Function.update 0 j t))
        (score ν F x j) 0) ∧
      (∀ j, j ≠ b → ∀ g : Fin J → ℝ,
        HasDerivAt (fun t : ℝ => baseLogLik ν F x b (Function.update g j (g j + t)))
          (gradBase ν F x b g j) 0) ∧
      (∀ j k, j ≠ b → k ≠ b →
        HasDerivAt (fun t : ℝ => gradBase ν F x b (Function.update 0 k t) j) (hess F x j k) 0) := by
  have two_le (j : Fin J) (hj : j ≠ b) : 2 ≤ J := by
    have hne : j.val ≠ b.val := fun h => hj (Fin.ext h)
    have hjlt := j.isLt
    have hblt := b.isLt
    omega
  have derivatives (j : Fin J) (hj : j ≠ b) :=
    (result_6 (two_le j hj) ν F x).1 b j hj
  refine ⟨?_, fun j hj => (derivatives j hj).1,
    fun j hj => (derivatives j hj).2.1, fun j k hj hk => (derivatives j hj).2.2 k hk⟩
  intro g
  unfold baseLogLik logLik
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp [integral_mul_const]
