-- Prove2me | solution 1 for HsVirial.edgeSet_overlapGraph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:25:10.884063+00:00
-- url     : https://prove2.me/submissions/882449a5-418c-4d91-a160-d641b94b2a8a

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_82.hex_d9.Thm_HsVirial_graphEdgeFinset_overlapGraph
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
omit [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution (x : Sym2 V → Bool) :
    (overlapGraph x).edgeSet = (activeEdgeFinset x : Set (Sym2 V)) := by
  rw [← coe_graphEdgeFinset (overlapGraph x), graphEdgeFinset_overlapGraph]
end HsVirial
