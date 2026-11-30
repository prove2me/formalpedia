-- Prove2me | solution 1 for HsVirial.graphSpanning_iff_connected_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:25:36.079303+00:00
-- url     : https://prove2.me/submissions/434c19f9-cc28-42a9-958e-95551f40b86b

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_83.hex_c1.Thm_HsVirial_IsGraphCycle_nonempty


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
theorem _root_.solution
    {G : SimpleGraph V} (hG : G.Connected) {A : Finset (Sym2 V)}
    (_hA : A ⊆ graphEdgeFinset G) :
    IsGraphSpanning G A ↔
      (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Connected := by
  constructor
  · intro hAspan
    letI : Nonempty V := hG.nonempty
    have hpre :
        (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Preconnected := by
      intro u v
      rw [hAspan]
      exact hG.preconnected u v
    exact SimpleGraph.Connected.mk hpre
  · intro hAconn
    funext u v
    apply propext
    constructor
    · intro huv
      exact hG.preconnected u v
    · intro huv
      exact hAconn.preconnected u v
end HsVirial
