-- Prove2me | Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
-- name    : SLT_GaussianSobolevDense_LipschitzMollification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:19:49.81371+00:00
-- url     : https://prove2.me/theorems/493f9ecf-7c12-5b09-b4ca-48386b0c8629
-- title:
--   Lipschitz Mollification
-- statement:
--   Definitions and structural lemmas for Lipschitz Mollification, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
namespace GaussianSobolev
variable {n : ℕ}
noncomputable def mollifierFirstMoment (n : ℕ) : ℝ :=
  ∫ z : E n, ‖z‖ * stdMollifierPi n 1 z
end GaussianSobolev


