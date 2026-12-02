-- Prove2me | solution 1 for BasicPackArb.Main.claim_2_2_b
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:40:43.173155+00:00
-- url     : https://prove2.me/submissions/10417051-eb3f-44eb-87af-c5afdffccf8e

import Mathlib.Combinatorics.Matroid.Rank.ENat
import Definitions.hex_a5.hex_fb.Def_BasicPackArb_Main_RootedDigraph
import Definitions.hex_6b.hex_16.Def_BasicPackArb_Main_ProofObjects

open BasicPackArb.Main

theorem solution {V Arc S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (D : Digraph V Arc) (π : S → V) (M : Matroid S) (hM : M.E = Set.univ)
    (hconn : MConnected D π M) (X : Finset V) (hX : IsTight D π M X) (v : V) (hvX : v ∈ X) :
    v ∈ D.reachSet X v ∧ D.reachSet X v ⊆ X ∧
      IsTight D π M (D.reachSet X v) ∧
      Dominates π M (D.reachSet X v) X := by
  classical
  let Y := D.reachSet X v
  have memY (y : V) : y ∈ Y ↔ y ∈ X ∧ D.ReachVia (fun _ => True) X y v := by
    simp [Y, Digraph.reachSet, Digraph.reachSetVia]
  have hvY : v ∈ Y := (memY v).mpr ⟨hvX, hvX, Relation.ReflTransGen.refl⟩
  have hYX : Y ⊆ X := fun y hy => ((memY y).mp hy).1
  have harcs : D.enteringArcs Y ⊆ D.enteringArcs X := by
    intro a ha
    obtain ⟨haD, htail, hhead⟩ := Finset.mem_filter.mp ha
    have htailX : D.tail a ∉ X := by
      intro ht
      apply htail
      apply (memY _).mpr
      refine ⟨ht, ht, ?_⟩
      exact Relation.ReflTransGen.head
        ⟨a, haD, trivial, rfl, rfl, ht, hYX hhead⟩ (((memY _).mp hhead).2.2)
    exact Finset.mem_filter.mpr ⟨haD, htailX, hYX hhead⟩
  have hd : (D.inDeg Y : ℕ∞) ≤ (D.inDeg X : ℕ∞) := by
    exact_mod_cast Finset.card_le_card harcs
  have hrsub : π ⁻¹' (Y : Set V) ⊆ π ⁻¹' (X : Set V) := fun s hs => hYX hs
  have hr := M.eRk_mono hrsub
  have hYconn := hconn Y ⟨v,hvY⟩
  change (D.inDeg X : ℕ∞) + M.eRk (π ⁻¹' (X : Set V)) = M.eRk Set.univ at hX
  have htight : IsTight D π M Y :=
    le_antisymm ((add_le_add hd hr).trans_eq hX) hYconn
  have hle : (D.inDeg X : ℕ∞) + M.eRk (π ⁻¹' (X : Set V)) ≤
      (D.inDeg X : ℕ∞) + M.eRk (π ⁻¹' (Y : Set V)) := by
    calc
      _ = M.eRk Set.univ := hX
      _ ≤ (D.inDeg Y : ℕ∞) + M.eRk (π ⁻¹' (Y : Set V)) := hYconn
      _ ≤ _ := add_le_add hd le_rfl
  have heq : M.eRk (π ⁻¹' (Y : Set V)) = M.eRk (π ⁻¹' (X : Set V)) :=
    le_antisymm hr ((ENat.add_le_add_iff_left (by simp)).mp hle)
  refine ⟨hvY, hYX, htight, ?_⟩
  intro s hs
  change M.eRk (insert s (π ⁻¹' (Y : Set V))) = M.eRk (π ⁻¹' (Y : Set V))
  apply le_antisymm
  · exact (M.eRk_mono (Set.insert_subset hs hrsub)).trans_eq heq.symm
  · exact M.eRk_mono (Set.subset_insert _ _)
