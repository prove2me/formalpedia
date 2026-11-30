-- Prove2me | solution 1 for RMT.matrixBernsteinIndividualMgf_piFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:38:28.183622+00:00
-- url     : https://prove2.me/submissions/37df29cf-7e43-443f-bf0c-dcb8fccfb6e4

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    (μs : Fin N → Measure (Matrix (Fin n) (Fin n) ℝ))
    [∀ i, IsProbabilityMeasure (μs i)] (l : ℝ) (i : Fin N) :
    matrixBernsteinIndividualMgf (Measure.pi μs) matrixBernsteinPiFamily l i =
      ∫ A : Matrix (Fin n) (Fin n) ℝ, NormedSpace.exp (l • A) ∂μs i := by
  let Mat : Type := Matrix (Fin n) (Fin n) ℝ
  letI : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat
  let f : Mat → Mat := fun A => NormedSpace.exp (l • A)
  have hmp : MeasurePreserving (fun p : Fin N → Mat => p i) (Measure.pi μs) (μs i) :=
    measurePreserving_eval (μ := μs) i
  have hf_meas :
      AEStronglyMeasurable f (Measure.map (fun p : Fin N → Mat => p i) (Measure.pi μs)) := by
    exact (NormedSpace.exp_continuous.comp (continuous_const_smul l)).aestronglyMeasurable
  calc
    matrixBernsteinIndividualMgf (Measure.pi μs) matrixBernsteinPiFamily l i =
        ∫ p : Fin N → Mat, f (p i) ∂Measure.pi μs := by
          rfl
    _ = ∫ A : Mat, f A ∂Measure.map (fun p : Fin N → Mat => p i) (Measure.pi μs) := by
          exact (integral_map (measurable_pi_apply i).aemeasurable hf_meas).symm
    _ = ∫ A : Mat, f A ∂μs i := by
          rw [hmp.map_eq]
end RMT
