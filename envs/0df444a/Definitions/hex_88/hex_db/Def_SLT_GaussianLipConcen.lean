-- Prove2me | Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
-- name    : SLT_GaussianLipConcen
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:25:10.018524+00:00
-- url     : https://prove2.me/theorems/88db77aa-4f88-5927-b0a2-0c844da7b0c0
-- title:
--   Gaussian Lip Concen
-- statement:
--   Definitions and structural lemmas for Gaussian Lip Concen, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
namespace GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
end GaussianLipConcen


