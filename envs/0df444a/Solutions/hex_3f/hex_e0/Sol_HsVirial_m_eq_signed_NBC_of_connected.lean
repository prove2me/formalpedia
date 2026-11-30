-- Prove2me | solution 1 for HsVirial.m_eq_signed_NBC_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:04.786051+00:00
-- url     : https://prove2.me/submissions/12c743f9-9b91-48bc-ac1e-33d1172b33c2

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_20.hex_2e.Thm_HsVirial_matroidParitySign_eq_neg_one_pow
import Theorems.hex_83.hex_27.Thm_HsVirial_graphicMatroid_spanning_iff_graphSpanning
import Theorems.hex_24.hex_d9.Thm_HsVirial_graphSpanning_iff_connected_of_connected
import Theorems.hex_a4.hex_dd.Thm_HsVirial_nbcBaseSubsets_graphic_eq_graphNBCBaseSubsets
import Theorems.hex_9e.hex_73.Thm_HsVirial_graphNBCBaseSubsets_card_eq_NBC_of_connected
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_3a.hex_89.Thm_HsVirial_graphEdgeFinset_fromEdgeSet
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
import Theorems.hex_a6.hex_2e.Thm_HsVirial_signed_spanning_eq_signed_nbc
import Theorems.hex_65.hex_7d.Thm_HsVirial_spanningSubsets_eq_graphSpanningSubsets
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} (hG : G.Connected) :
    m G = (-1 : Int) ^ (Fintype.card V - 1) * (NBC G : Int) := by
  classical
  have hground : (graphicMatroid G).E = G.edgeSet := graphicMatroid_ground G
  have hspan : ∀ A : Finset (Sym2 V), A ⊆ graphEdgeFinset G →
      ((graphicMatroid G).Spanning (A : Set (Sym2 V)) ↔ IsGraphSpanning G A) :=
    fun A hA => graphicMatroid_spanning_iff_graphSpanning hA
  have hspanEq := spanningSubsets_eq_graphSpanningSubsets hground hspan
  have hconnEq : connectedEdgeSubsets G = graphSpanningSubsets G := by
    ext A
    simp only [connectedEdgeSubsets, graphSpanningSubsets, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hA, hconn⟩
      exact ⟨hA, (graphSpanning_iff_connected_of_connected hG hA).mpr hconn⟩
    · rintro ⟨hA, hspanA⟩
      exact ⟨hA, (graphSpanning_iff_connected_of_connected hG hA).mp hspanA⟩
  have hbaseEq := nbcBaseSubsets_graphic_eq_graphNBCBaseSubsets G
  have hsign : ∀ A ∈ graphNBCBaseSubsets G,
      matroidParitySign A.card = (-1 : Int) ^ (Fintype.card V - 1) := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAground, hforest, hspanA, hgood⟩
    have hAground' : A ⊆ graphEdgeFinset G := Finset.mem_powerset.mp hAground
    have htree : (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).IsTree := by
      exact ⟨(graphSpanning_iff_connected_of_connected hG hAground').mp hspanA,
        hforest.2⟩
    letI : Fintype (SimpleGraph.fromEdgeSet
        (A : Set (Sym2 V))).edgeSet := Fintype.ofFinite _
    have hcard := htree.card_edgeFinset
    have hnative : graphEdgeFinset
        (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))) =
        (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).edgeFinset := by
      apply Finset.coe_injective
      simp
    rw [← hnative, graphEdgeFinset_fromEdgeSet hforest.1] at hcard
    have hcard' : A.card = Fintype.card V - 1 := by
      have : A.card + 1 = Fintype.card V := hcard
      omega
    rw [hcard', matroidParitySign_eq_neg_one_pow]
  calc
    m G = ∑ A ∈ graphSpanningSubsets G, matroidParitySign A.card := by
      rw [m, hconnEq]
    _ = signedSpanningSum (graphicMatroid G) := by
      rw [signedSpanningSum, hspanEq]
    _ = signedNBCSum (graphicMatroid G) := signed_spanning_eq_signed_nbc _
    _ = ∑ A ∈ graphNBCBaseSubsets G, matroidParitySign A.card := by
      rw [signedNBCSum, hbaseEq]
    _ = (-1 : Int) ^ (Fintype.card V - 1) * (NBC G : Int) := by
      rw [← graphNBCBaseSubsets_card_eq_NBC_of_connected hG]
      calc
        (∑ A ∈ graphNBCBaseSubsets G, matroidParitySign A.card) =
            ∑ _A ∈ graphNBCBaseSubsets G,
              (-1 : Int) ^ (Fintype.card V - 1) := by
          apply Finset.sum_congr rfl
          intro A hA
          exact hsign A hA
        _ = (-1 : Int) ^ (Fintype.card V - 1) *
              (graphNBCBaseSubsets G).card := by
          simp [Finset.sum_const, mul_comm]
end HsVirial
