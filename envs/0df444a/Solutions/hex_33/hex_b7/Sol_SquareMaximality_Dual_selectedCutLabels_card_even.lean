-- Prove2me | solution 1 for SquareMaximality.Dual.selectedCutLabels_card_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:57:29.39646+00:00
-- url     : https://prove2.me/submissions/a96fd27b-51bd-4ca6-aad5-6d90aac074ba

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Theorems.hex_ab.hex_1d.Thm_SquareMaximality_Dual_even_endpointInSet_card_add_crossIndicator

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype
namespace SquareMaximality.Dual
theorem _root_.solution
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : LabeledMultigraph V E) (B : Finset E) (C : Set V)
    (hloop : ∀ e ∈ B, ¬G.IsLoop e)
    (heven : ∀ v, Even (Nat.card (SelectedIncidentLabels G B v))) :
    Even ((B ∩ cutLabels G C).card) := by
  classical
  letI : Fintype {v : V // v ∈ C} := Fintype.ofFinite _
  have hincidence :
      (∑ v : {v : V // v ∈ C},
          Nat.card (SelectedIncidentLabels G B v.1)) =
        ∑ e : {e : E // e ∈ B},
          Nat.card {v : V // v ∈ G.ends e.1 ∧ v ∈ C} := by
    rw [← Nat.card_sigma,
      Nat.card_congr (sigmaSelectedIncidentLabelsInSetEquiv G B C),
      Nat.card_sigma]
  have hleftEven : Even (∑ v : {v : V // v ∈ C},
      Nat.card (SelectedIncidentLabels G B v.1)) := by
    apply Finset.even_sum
    intro v _
    exact heven v.1
  have htotalEven : Even
      (∑ e : {e : E // e ∈ B},
        (Nat.card {v : V // v ∈ G.ends e.1 ∧ v ∈ C} +
          Nat.card {_u : Unit // sym2CrossesSet C (G.ends e.1)})) := by
    apply Finset.even_sum
    intro e _
    exact even_endpointInSet_card_add_crossIndicator C (G.ends e.1)
      (hloop e.1 e.2)
  rw [Finset.sum_add_distrib, ← hincidence] at htotalEven
  have hindicator :
      (∑ e : {e : E // e ∈ B},
          Nat.card {_u : Unit // sym2CrossesSet C (G.ends e.1)}) =
        (B ∩ cutLabels G C).card := by
    rw [← Nat.card_sigma,
      Nat.card_congr (sigmaCrossIndicatorEquivSelectedCutLabels G B C),
      Nat.card_eq_finsetCard]
  rw [hindicator] at htotalEven
  exact (Nat.even_add.mp htotalEven).mp hleftEven
end SquareMaximality.Dual
