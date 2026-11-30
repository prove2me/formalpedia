-- Prove2me | solution 1 for GaussianLipConcen.exp_mollify_tendsto_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:57:21.70834+00:00
-- url     : https://prove2.me/submissions/c340989c-d8dc-4bbd-97d9-a175d3bba781

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_42.hex_71.Thm_GaussianSobolev_mollify_tendsto_of_lipschitz


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ) (x : 𝔼) :
    Tendsto (fun ε => exp (t * mollify ε f x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (exp (t * f x))) := by
  have h_moll := mollify_tendsto_of_lipschitz hf x
  exact (continuous_exp.tendsto _).comp ((continuous_const.mul continuous_id).tendsto (f x) |>.comp h_moll)
end GaussianLipConcen
