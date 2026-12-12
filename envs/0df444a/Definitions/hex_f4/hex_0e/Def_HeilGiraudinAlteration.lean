-- Prove2me | Definitions.hex_f4.hex_0e.Def_HeilGiraudinAlteration
-- name    : HeilGiraudinAlteration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:29:48.059907+00:00
-- url     : https://prove2.me/theorems/f40ea7c2-00ca-5b25-80b2-0f6e635e89a4
-- title:
--   Heilbronn Giraudin module GiraudinAlteration
-- statement:
--   Module `GiraudinAlteration` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinAlteration.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Mathlib
import Definitions.hex_2f.hex_13.Def_HeilHeilbronnStatement
import Definitions.hex_98.hex_e0.Def_HeilGridBridge

/-!
Finite alteration lemma for the Giraudin sampling argument. This is a local,
self-contained specialization of the existing openai/math Heilbronn alteration
machinery: bound expected colliding pairs and bad triples, then delete one
vertex from every offending edge.
-/

namespace Heilbronn.Giraudin.Alteration

noncomputable section

open Finset

/-- Remove at most one vertex per nonempty forbidden edge, retaining a subset
with no forbidden edge. -/
theorem exists_subset_card_eq_avoiding {α : Type*} (S : Finset α)
    (F : Finset (Finset α)) (hne : ∀ B ∈ F, B.Nonempty)
    (n : ℕ) (hbudget : n + F.card ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = n ∧ ∀ B ∈ F, ¬ B ⊆ T := by
  classical
  let chooseVertex (B : {B // B ∈ F}) : α := (hne B.1 B.2).choose
  have chooseVertex_mem (B : {B // B ∈ F}) : chooseVertex B ∈ B.1 :=
    (hne B.1 B.2).choose_spec
  let D : Finset α := F.attach.image chooseVertex
  have hD : D.card ≤ F.card := by
    calc
      D.card ≤ F.attach.card := Finset.card_image_le
      _ = F.card := Finset.card_attach
  let U := S \ D
  have hSU : S.card ≤ U.card + F.card := by
    dsimp [U]
    calc
      S.card ≤ (S \ D).card + D.card := Finset.card_le_card_sdiff_add_card
      _ ≤ (S \ D).card + F.card := Nat.add_le_add_left hD _
  have hnu : n ≤ U.card := by omega
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hnu
  refine ⟨T, hTU.trans (Finset.sdiff_subset), hTcard, ?_⟩
  intro B hB hBT
  let b : {B // B ∈ F} := ⟨B, hB⟩
  have hbD : chooseVertex b ∈ D :=
    Finset.mem_image.mpr ⟨b, Finset.mem_attach _ _, rfl⟩
  have hbT : chooseVertex b ∈ T := hBT (chooseVertex_mem b)
  have hbU : chooseVertex b ∈ U := hTU hbT
  exact (Finset.mem_sdiff.mp hbU).2 hbD

/-- The offending two-element subsets of the sample index set. -/
noncomputable def collisionEdges {ι β : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → β) : Finset (Finset ι) := by
  classical
  exact (S.powersetCard 2).filter (fun e =>
    ∃ i ∈ e, ∃ j ∈ e, i ≠ j ∧ f i = f j)

/-- The offending three-element subsets of the sample index set. -/
noncomputable def badTripleEdges {ι β : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → β) (bad : β → β → β → Prop) : Finset (Finset ι) := by
  classical
  exact (S.powersetCard 3).filter (fun e =>
    ∃ i ∈ e, ∃ j ∈ e, ∃ k ∈ e,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ bad (f i) (f j) (f k))

/-- Unpack membership in the existential three-index bad-edge family. -/
theorem mem_badTripleEdges_iff {ι β : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → β) (bad : β → β → β → Prop) (e : Finset ι) :
    e ∈ badTripleEdges S f bad ↔
      e ∈ S.powersetCard 3 ∧
        ∃ i ∈ e, ∃ j ∈ e, ∃ k ∈ e,
          i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ bad (f i) (f j) (f k) := by
  classical
  simp [badTripleEdges]

/-- Any two-element edge's collision probability is controlled by the
coordinate marginal of its two vertices. -/
theorem collision_edge_probability_le {Ω ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → β) (e : Finset ι) (p : ℝ)
    (he : e ∈ S.powersetCard 2)
    (hcoord : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ ω ∈ outcomes, if f ω i = f ω j then weight ω else 0) ≤ p) :
    (∑ ω ∈ outcomes, if e ∈ collisionEdges S (f ω) then weight ω else 0) ≤ p := by
  classical
  obtain ⟨i, j, hij, heij⟩ := Finset.card_eq_two.mp
    ((Finset.mem_powersetCard.mp he).2)
  have hi : i ∈ S := (Finset.mem_powersetCard.mp he).1 (by simp [heij])
  have hj : j ∈ S := (Finset.mem_powersetCard.mp he).1 (by simp [heij])
  have hsub : ({i, j} : Finset ι) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj
  have hevent (ω : Ω) : e ∈ collisionEdges S (f ω) ↔ f ω i = f ω j := by
    simp [collisionEdges, heij, hij, hsub, eq_comm]
  simpa only [hevent] using hcoord i hi j hj hij

theorem pair_mem_collisionEdges {ι β : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → β) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hf : f i = f j) :
    {i, j} ∈ collisionEdges S f := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hij⟩, ?_⟩
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj
  · exact ⟨i, by simp, j, by simp, hij, hf⟩

theorem triple_mem_badTripleEdges {ι β : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → β) (bad : β → β → β → Prop) {i j k : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hbad : bad (f i) (f j) (f k)) :
    {i, j, k} ∈ badTripleEdges S f bad := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_,
    Finset.card_triple_eq_three_iff.mpr ⟨hij, hik, hjk⟩⟩, ?_⟩
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hi (And.intro hj hk)
  · exact ⟨i, by simp, j, by simp, k, by simp, hij, hik, hjk, hbad⟩

theorem exists_sample_subset_avoiding {ι β : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → β) (bad : β → β → β → Prop) (n : ℕ)
    (hbudget : n + (collisionEdges S f).card +
      (badTripleEdges S f bad).card ≤ S.card) :
    ∃ T : Finset ι, T ⊆ S ∧ T.card = n ∧ Set.InjOn f (T : Set ι) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
        i ≠ j → i ≠ k → j ≠ k → ¬ bad (f i) (f j) (f k) := by
  classical
  let F := collisionEdges S f ∪ badTripleEdges S f bad
  have hne : ∀ e ∈ F, e.Nonempty := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · have hc : e.card = 2 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      exact Finset.card_pos.mp (by omega)
    · have hc : e.card = 3 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      exact Finset.card_pos.mp (by omega)
  have hFcard : F.card ≤ (collisionEdges S f).card +
      (badTripleEdges S f bad).card := Finset.card_union_le _ _
  obtain ⟨T, hTS, hcard, havoid⟩ :=
    exists_subset_card_eq_avoiding S F hne n (by omega)
  refine ⟨T, hTS, hcard, ?_, ?_⟩
  · intro i hi j hj hf
    change i ∈ T at hi
    change j ∈ T at hj
    by_contra hij
    have he : {i, j} ∈ F := Finset.mem_union_left _
      (pair_mem_collisionEdges S f (hTS hi) (hTS hj) hij hf)
    exact havoid _ he (by simpa only [Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro hi hj)
  · intro i hi j hj k hk hij hik hjk hbad
    have he : {i, j, k} ∈ F := Finset.mem_union_right _
      (triple_mem_badTripleEdges S f bad (hTS hi) (hTS hj) (hTS hk)
        hij hik hjk hbad)
    exact havoid _ he (by simpa only [Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro hi (And.intro hj hk))

/-- Weighted counting exchanges the sum over outcomes with the sum over
forbidden edges. -/
theorem weighted_card_le {Ω α : Type*} [DecidableEq α]
    (outcomes : Finset Ω) (E : Finset α) (weight : Ω → ℝ)
    (A : Ω → Finset α) (bound : ℝ)
    (hA : ∀ ω ∈ outcomes, A ω ⊆ E)
    (hmarginal : ∀ a ∈ E,
      (∑ ω ∈ outcomes, if a ∈ A ω then weight ω else 0) ≤ bound) :
    (∑ ω ∈ outcomes, weight ω * (A ω).card) ≤ (E.card : ℝ) * bound := by
  classical
  have hsum (ω : Ω) (hω : ω ∈ outcomes) :
      ((A ω).card : ℝ) = ∑ a ∈ E, if a ∈ A ω then 1 else 0 := by
    have hfilter : E.filter (fun a => a ∈ A ω) = A ω := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun ha => ⟨hA ω hω ha, ha⟩⟩
    rw [Finset.sum_boole, hfilter]
  calc
    (∑ ω ∈ outcomes, weight ω * (A ω).card) =
        ∑ ω ∈ outcomes, ∑ a ∈ E, if a ∈ A ω then weight ω else 0 := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [hsum ω hω, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> simp
    _ = ∑ a ∈ E, ∑ ω ∈ outcomes,
        if a ∈ A ω then weight ω else 0 := Finset.sum_comm
    _ ≤ ∑ _a ∈ E, bound := Finset.sum_le_sum hmarginal
    _ = _ := by simp

/-- A normalized nonnegative weighted average below `m` has an outcome
whose integer-valued statistic is less than `m`. -/
theorem exists_nat_lt_of_weighted_sum_lt {Ω : Type*} (outcomes : Finset Ω)
    (weight : Ω → ℝ) (g : Ω → ℕ) (m : ℕ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hmean : (∑ ω ∈ outcomes, weight ω * g ω) < (m : ℝ)) :
    ∃ ω ∈ outcomes, g ω < m := by
  classical
  by_contra hnone
  push Not at hnone
  have hle : (m : ℝ) ≤ ∑ ω ∈ outcomes, weight ω * g ω := by
    calc
      (m : ℝ) = ∑ ω ∈ outcomes, weight ω * m := by
        rw [← Finset.sum_mul, hnorm, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun ω hω =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast hnone ω hω) (hweight ω hω)
  exact (not_lt_of_ge hle) hmean

/-- Expected number of forbidden edges below the number that can be removed
leaves an outcome with a subset of exactly `n` good, distinct images. -/
theorem exists_good_sample_of_marginal_bounds {Ω ι β : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → β) (bad : β → β → β → Prop) (n : ℕ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hn : n ≤ S.card) (p q : ℝ)
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes, if e ∈ collisionEdges S (f ω) then weight ω else 0) ≤ p)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes, if e ∈ badTripleEdges S (f ω) bad then weight ω else 0) ≤ q)
    (hsmall : (Nat.choose S.card 2 : ℝ) * p +
      (Nat.choose S.card 3 : ℝ) * q < ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ ω ∈ outcomes, ∃ T : Finset ι, T ⊆ S ∧ T.card = n ∧
      Set.InjOn (f ω) (T : Set ι) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
        i ≠ j → i ≠ k → j ≠ k → ¬ bad (f ω i) (f ω j) (f ω k) := by
  classical
  have hpairMean := weighted_card_le outcomes (S.powersetCard 2) weight
    (fun ω => collisionEdges S (f ω)) p
    (fun ω _ => Finset.filter_subset _ _) hpair
  have htripleMean := weighted_card_le outcomes (S.powersetCard 3) weight
    (fun ω => badTripleEdges S (f ω) bad) q
    (fun ω _ => Finset.filter_subset _ _) htriple
  simp only [Finset.card_powersetCard] at hpairMean htripleMean
  let g : Ω → ℕ := fun ω =>
    (collisionEdges S (f ω)).card + (badTripleEdges S (f ω) bad).card
  have hmean : (∑ ω ∈ outcomes, weight ω * g ω) <
      ((S.card - n + 1 : ℕ) : ℝ) := by
    calc
      (∑ ω ∈ outcomes, weight ω * g ω) =
          (∑ ω ∈ outcomes, weight ω * (collisionEdges S (f ω)).card) +
          (∑ ω ∈ outcomes, weight ω * (badTripleEdges S (f ω) bad).card) := by
        simp only [g, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      _ ≤ (Nat.choose S.card 2 : ℝ) * p +
          (Nat.choose S.card 3 : ℝ) * q := add_le_add hpairMean htripleMean
      _ < _ := hsmall
  obtain ⟨ω, hω, hg⟩ := exists_nat_lt_of_weighted_sum_lt outcomes weight g
    (S.card - n + 1) hweight hnorm hmean
  have hbudget : n + (collisionEdges S (f ω)).card +
      (badTripleEdges S (f ω) bad).card ≤ S.card := by
    dsimp [g] at hg
    omega
  obtain ⟨T, hTS, hcard, hinj, hgood⟩ :=
    exists_sample_subset_avoiding S (f ω) bad n hbudget
  exact ⟨ω, hω, T, hTS, hcard, hinj, hgood⟩

end

/-- Convert the abstract alteration output directly to a point configuration.
This isolates all geometry of the eventual Giraudin construction in the point
map, box bound, and determinant/area bad-triple predicate. -/
theorem exists_point_set_of_marginal_bounds {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → OAI.Problem355.Point) (n : ℕ) (δ : ℝ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hn : n ≤ S.card) (p q : ℝ)
    (hpoint : ∀ ω ∈ outcomes, ∀ i ∈ S,
      OAI.Problem355.pointInUnitSquare (f ω i))
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes, if e ∈ collisionEdges S (f ω) then weight ω else 0) ≤ p)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes,
        if e ∈ badTripleEdges S (f ω)
          (fun a b c => OAI.Problem355.triangleArea a b c < δ)
        then weight ω else 0) ≤ q)
    (hsmall : (Nat.choose S.card 2 : ℝ) * p +
      (Nat.choose S.card 3 : ℝ) * q < ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ ω ∈ outcomes, ∃ P : Finset OAI.Problem355.Point,
      P.card = n ∧ OAI.Problem355.pointsInUnitSquare P ∧
        OAI.Problem355.triangleAreasAtLeast P δ := by
  classical
  obtain ⟨ω, hω, T, hTS, hTcard, hinj, hgood⟩ :=
    exists_good_sample_of_marginal_bounds outcomes weight S f
      (fun a b c => OAI.Problem355.triangleArea a b c < δ)
      n hweight hnorm hn p q hpair htriple hsmall
  let P := T.image (f ω)
  refine ⟨ω, hω, P, ?_, ?_, ?_⟩
  · dsimp [P]
    calc
      (T.image (f ω)).card = T.card :=
        Finset.card_image_iff.mpr (fun i hi j hj hij => hinj hi hj hij)
      _ = n := hTcard
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact hpoint ω hω i (hTS hi)
  · intro a ha b hb c hc hab hac hbc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    have hij : i ≠ j := fun he => hab (congrArg (f ω) he)
    have hik : i ≠ k := fun he => hac (congrArg (f ω) he)
    have hjk : j ≠ k := fun he => hbc (congrArg (f ω) he)
    have hnot := hgood i hi j hj k hk hij hik hjk
    exact not_lt.mp hnot


/-- Point-set version of alteration for collision-free bad triples. A small
area triple among the retained points has pairwise distinct outputs, so it is
exactly an event counted by this triple predicate. -/
theorem exists_point_set_of_distinct_marginal_bounds {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → OAI.Problem355.Point) (n : ℕ) (δ : ℝ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hn : n ≤ S.card) (p q : ℝ)
    (hpoint : ∀ ω ∈ outcomes, ∀ i ∈ S,
      OAI.Problem355.pointInUnitSquare (f ω i))
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes, if e ∈ collisionEdges S (f ω) then weight ω else 0) ≤ p)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes,
        if e ∈ badTripleEdges S (f ω)
          (fun a b c => OAI.Problem355.triangleArea a b c < δ ∧
            a ≠ b ∧ a ≠ c ∧ b ≠ c)
        then weight ω else 0) ≤ q)
    (hsmall : (Nat.choose S.card 2 : ℝ) * p +
      (Nat.choose S.card 3 : ℝ) * q < ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ ω ∈ outcomes, ∃ P : Finset OAI.Problem355.Point,
      P.card = n ∧ OAI.Problem355.pointsInUnitSquare P ∧
        OAI.Problem355.triangleAreasAtLeast P δ := by
  classical
  obtain ⟨ω, hω, T, hTS, hTcard, hinj, hgood⟩ :=
    exists_good_sample_of_marginal_bounds outcomes weight S f
      (fun a b c => OAI.Problem355.triangleArea a b c < δ ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c)
      n hweight hnorm hn p q hpair htriple hsmall
  let P := T.image (f ω)
  refine ⟨ω, hω, P, ?_, ?_, ?_⟩
  · dsimp [P]
    calc
      (T.image (f ω)).card = T.card :=
        Finset.card_image_iff.mpr (fun i hi j hj hij => hinj hi hj hij)
      _ = n := hTcard
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact hpoint ω hω i (hTS hi)
  · intro a ha b hb c hc hab hac hbc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    have hij : i ≠ j := fun he => hab (congrArg (f ω) he)
    have hik : i ≠ k := fun he => hac (congrArg (f ω) he)
    have hjk : j ≠ k := fun he => hbc (congrArg (f ω) he)
    have hnot := hgood i hi j hj k hk hij hik hjk
    by_contra hlt
    exact hnot ⟨lt_of_not_ge hlt, hab, hac, hbc⟩

/-- Convert the sample-size lower bound into the reciprocal-square area
estimate used by the Giraudin exponent argument. -/
theorem sample_area_to_inverse_square {A N τ n : ℝ}
    (hN : 0 < N) (hτ : 0 < τ) (hn : 0 < n)
    (hscale : A^2 * N^3 / τ ≤ 4 * n^2) :
    A^2 / (64 * n^2) ≤ τ / (16 * N^3) := by
  have hmul : A^2 * N^3 ≤ 4 * n^2 * τ := (div_le_iff₀ hτ).mp hscale
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 64 * n^2)
    (by positivity : (0 : ℝ) < 16 * N^3)]
  nlinarith

/-- Integer determinant version of the alteration bridge. A family of grid
columns in the projective box, together with uniform pair/triple marginal
bounds and a uniform determinant exclusion, yields the corresponding planar
point configuration. -/
theorem exists_projected_grid_set_of_marginal_bounds
    {Ω ι : Type*} [DecidableEq ι] (outcomes : Finset Ω)
    (weight : Ω → ℝ) (S : Finset ι)
    (u : Ω → ι → Heilbronn.Grid.Column) (n : ℕ) (N τ : ℤ)
    (hN : 0 < N) (hτ : 0 ≤ τ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hn : n ≤ S.card) (p q : ℝ)
    (hbox : ∀ ω ∈ outcomes, ∀ i ∈ S,
      OAI.Problem355.Homogeneous.InBox (N : ℝ)
        (Heilbronn.Grid.castColumn (u ω i)))
    (hdet : ∀ ω ∈ outcomes, ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
      i ≠ j → i ≠ k → j ≠ k →
        τ ≤ |(Heilbronn.Grid.columns (u ω i) (u ω j) (u ω k)).det|)
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes,
        if e ∈ collisionEdges S (fun i => Heilbronn.Grid.project (u ω i))
          then weight ω else 0) ≤ p)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes,
        if e ∈ badTripleEdges S (fun i => Heilbronn.Grid.project (u ω i))
          (fun a b c => OAI.Problem355.triangleArea a b c <
            (τ : ℝ) / (16 * (N : ℝ)^3))
        then weight ω else 0) ≤ q)
    (hsmall : (Nat.choose S.card 2 : ℝ) * p +
      (Nat.choose S.card 3 : ℝ) * q < ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ ω ∈ outcomes, ∃ P : Finset OAI.Problem355.Point,
      P.card = n ∧ OAI.Problem355.pointsInUnitSquare P ∧
        OAI.Problem355.triangleAreasAtLeast P ((τ : ℝ) / (16 * (N : ℝ)^3)) := by
  classical
  let f : Ω → ι → OAI.Problem355.Point := fun ω i =>
    Heilbronn.Grid.project (u ω i)
  have hpoint : ∀ ω ∈ outcomes, ∀ i ∈ S,
      OAI.Problem355.pointInUnitSquare (f ω i) := by
    intro ω hω i hi
    exact OAI.Problem355.Homogeneous.project_in_unit_square
      (by exact_mod_cast hN) (hbox ω hω i hi)
  have hdet' : ∀ ω ∈ outcomes, ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
      i ≠ j → i ≠ k → j ≠ k →
        (τ : ℝ) / (16 * (N : ℝ)^3) ≤
          OAI.Problem355.triangleArea (f ω i) (f ω j) (f ω k) := by
    intro ω hω i hi j hj k hk hij hik hjk
    exact Heilbronn.Grid.project_area_lower hN hτ
      (hbox ω hω i hi) (hbox ω hω j hj) (hbox ω hω k hk)
      (hdet ω hω i hi j hj k hk hij hik hjk)
  have htriple' : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes,
        if e ∈ badTripleEdges S (f ω)
          (fun a b c => OAI.Problem355.triangleArea a b c <
            (τ : ℝ) / (16 * (N : ℝ)^3))
        then weight ω else 0) ≤ q := by
    simpa only [f] using htriple
  exact exists_point_set_of_marginal_bounds outcomes weight S f n
    ((τ : ℝ) / (16 * (N : ℝ)^3)) hweight hnorm hn p q hpoint hpair htriple' hsmall

end Heilbronn.Giraudin.Alteration

#print axioms Heilbronn.Giraudin.Alteration.mem_badTripleEdges_iff
#print axioms Heilbronn.Giraudin.Alteration.collision_edge_probability_le
#print axioms Heilbronn.Giraudin.Alteration.sample_area_to_inverse_square
#print axioms Heilbronn.Giraudin.Alteration.exists_good_sample_of_marginal_bounds
#print axioms Heilbronn.Giraudin.Alteration.exists_point_set_of_marginal_bounds
#print axioms Heilbronn.Giraudin.Alteration.exists_projected_grid_set_of_marginal_bounds


