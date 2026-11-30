-- Prove2me | Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
-- name    : SLT_GaussianSobolevDense_Cutoff
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:10:59.188158+00:00
-- url     : https://prove2.me/theorems/b4a15cb0-b3ce-5fe4-9fec-8c51d2db09b5
-- title:
--   Cutoff
-- statement:
--   Definitions and structural lemmas for Cutoff, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
namespace GaussianSobolev
variable {n : ℕ}
end GaussianSobolev


