-- Prove2me | Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
-- name    : GreedyUniformity_Model
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:43:34.100521+00:00
-- url     : https://prove2.me/theorems/68b07011-616b-573f-8a7f-2ce9a6603210
-- title:
--   Model
-- statement:
--   Definitions and structural lemmas for Model, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Model.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators
namespace GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
def IsIndependent (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ G.Adj u v
def IsMaximalIndependentOn (G : SimpleGraph V) (S I : Finset V) : Prop :=
  I ⊆ S ∧ IsIndependent G I ∧
    ∀ ⦃w⦄, w ∈ S → w ∉ I → ∃ u ∈ I, G.Adj u w
def IsMaximalIndependent (G : SimpleGraph V) (I : Finset V) : Prop :=
  IsMaximalIndependentOn G Finset.univ I
noncomputable def maximalIndependentSets (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsMaximalIndependent G)
def greedyStep (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (v : V) : Finset V :=
  if ∃ u ∈ I, G.Adj u v then I else insert v I
def greedyScan (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → List V → Finset V
  | I, [] => I
  | I, v :: l => greedyScan G (greedyStep G I v) l
def greedyList (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) : Finset V :=
  greedyScan G ∅ l
noncomputable def vertexOrders : Finset (List V) := by
  classical
  exact (Finset.univ.toList.permutations).toFinset
def IsVertexOrder (l : List V) : Prop :=
  l.Perm Finset.univ.toList
noncomputable def greedyOutput (G : SimpleGraph V) (l : List V) : Finset V := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  exact greedyList G l
def Precedes (l : List V) (u v : V) : Prop :=
  ∃ a b c : List V, l = a ++ u :: b ++ v :: c
def PriorityCertificate (G : SimpleGraph V) (I : Finset V) (l : List V) : Prop :=
  IsVertexOrder l ∧ IsMaximalIndependent G I ∧
    ∀ ⦃w⦄, w ∉ I → ∃ u ∈ I, G.Adj u w ∧ Precedes l u w
noncomputable def fibre (G : SimpleGraph V) (I : Finset V) : Finset (List V) := by
  classical
  exact vertexOrders.filter fun l => greedyOutput G l = I
noncomputable def fibreCount (G : SimpleGraph V) (I : Finset V) : ℕ :=
  (fibre G I).card
def UniformFibres (G : SimpleGraph V) : Prop :=
  ∀ ⦃I J : Finset V⦄,
    IsMaximalIndependent G I →
    IsMaximalIndependent G J →
    fibreCount G I = fibreCount G J
noncomputable def greedyProb (G : SimpleGraph V) (I : Finset V) : ℚ :=
  (fibreCount G I : ℚ) / ((vertexOrders (V := V)).card : ℚ)
noncomputable def uniformProb (G : SimpleGraph V) (I : Finset V) : ℚ := by
  classical
  exact if IsMaximalIndependent G I then
    1 / ((maximalIndependentSets G).card : ℚ)
  else 0
def GreedyLawEqUniform (G : SimpleGraph V) : Prop :=
  ∀ I : Finset V, greedyProb G I = uniformProb G I
noncomputable def bias (G : SimpleGraph V) : ℚ :=
  (1 / 2 : ℚ) *
    ∑ I ∈ maximalIndependentSets G,
      |greedyProb G I - 1 / ((maximalIndependentSets G).card : ℚ)|
end GreedyUniformity


