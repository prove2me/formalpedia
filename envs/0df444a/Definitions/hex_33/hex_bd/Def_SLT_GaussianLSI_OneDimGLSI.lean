-- Prove2me | Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
-- name    : SLT_GaussianLSI_OneDimGLSI
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:20:28.23214+00:00
-- url     : https://prove2.me/theorems/33bd62a8-280e-5d89-b293-336b9e95c4fc
-- title:
--   One Dim GLSI
-- statement:
--   Definitions and structural lemmas for One Dim GLSI, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean

import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
set_option autoImplicit false
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
namespace GaussianSobolevReal
open LogSobolev
noncomputable section
variable {μ : Measure ℝ}
def phi (t : ℝ) : ℝ := t * Real.log t
end
end GaussianSobolevReal


