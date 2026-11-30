-- Prove2me | Definitions.hex_cb.hex_11.Def_SLT_Dudley
-- name    : SLT_Dudley
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:55:38.990006+00:00
-- url     : https://prove2.me/theorems/cb112f56-3104-5f1e-926c-76f546346aaa
-- title:
--   Dudley
-- statement:
--   Definitions and structural lemmas for Dudley, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
def denseSeqInTB {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty) (n : ℕ) : ↥s :=
  letI : Nonempty (↥s) := hsne.to_subtype
  letI : SeparableSpace (↥s) := hs.isSeparable.separableSpace
  denseSeq (↥s) n
set_option maxHeartbeats 400000


