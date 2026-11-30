-- Prove2me | solution 1 for MixedCloning.Optimal.haar_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:14.461374+00:00
-- url     : https://prove2.me/submissions/ee9090f7-d9fd-4690-8174-805720c17813

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

open MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

lemma haarMulRight_map (d : ℕ) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    (haar d).map (fun U => U * V) = haar d := by
  have hc : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => U * V) :=
    continuous_id.mul continuous_const
  have : IsProbabilityMeasure ((haar d).map (fun U => U * V)) :=
    Measure.isProbabilityMeasure_map hc.aemeasurable
  have : (haar d).IsHaarMeasure := by
    unfold haar; infer_instance
  have : ((haar d).map (fun U => U * V)).IsHaarMeasure :=
    Measure.isHaarMeasure_map_mul_right (haar d) V
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem solution (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup (Fin d) ℂ → E) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    ∫ U, f (U * V) ∂haar d = ∫ U, f U ∂haar d := by
  have he : MeasurableEmbedding (fun U : Matrix.unitaryGroup (Fin d) ℂ => U * V) :=
    (Homeomorph.mulRight V).measurableEmbedding
  rw [← he.integral_map, haarMulRight_map]
