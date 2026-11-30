-- Prove2me | Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
-- name    : SLT_GaussianLSI_OneDimGLSICompSmo
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:15:57.054219+00:00
-- url     : https://prove2.me/theorems/19e5a03e-e21a-527a-a60f-ff4bbac67e40
-- title:
--   One Dim GLSIComp Smo
-- statement:
--   Definitions and structural lemmas for One Dim GLSIComp Smo, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSICompSmo.lean

import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology
open scoped ENNReal Topology
open EfronSteinApp GaussianPoincare BernoulliLSI
namespace GaussianLSI
end GaussianLSI
end


