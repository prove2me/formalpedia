-- Prove2me | Definitions.hex_3a.hex_76.Def_MTightCornerNominalGenerators
-- name    : MTightCornerNominalGenerators
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:09:20.78431+00:00
-- url     : https://prove2.me/theorems/3a760edb-213a-55a6-bd50-c39673518792
-- title:
--   Matroid prophet module Submission.TightCorner.NominalGenerators
-- statement:
--   Module `Submission.TightCorner.NominalGenerators` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/NominalGenerators.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_f4.hex_54.Def_MTightCornerGeneratorExtension
import Definitions.hex_41.hex_09.Def_MOAIProbabilityMatroidProphetResidualStatistics
import Definitions.hex_c7.hex_8b.Def_MOAIProbabilityMatroidProphetResidualWitnesses

/-!
Independent, exactly rank-sized generator choices for every nominal activation layer. This
repackages the source's layerwise conditional-rank witnesses so each layer's generators extend an
actual independent basis of its control set.
-/

namespace TightCorner

open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

/-- Every nominal layer admits a basis of its control set and a conditional-rank-sized generator
set outside that control's closure. The combined set is independent and spans the layer. -/
theorem nominal_independent_generators
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U : Finset α) (O : Set α) (ε : Fin 2) :
    ∃ R K : ParityWindow (activation h) ε → Set α,
      (∀ b, M.IsBasis (R b)
        (nominalPath M hE κ D C h (b.val.val - 2) ∪
          lowerCompetition M hE κ D C T b.val.val h)) ∧
      (∀ b, K b ⊆
        (nominalLayerSet M hE κ D C h (U : Set α) ε b \ O) \
          M.closure (nominalPath M hE κ D C h (b.val.val - 2) ∪
            lowerCompetition M hE κ D C T b.val.val h)) ∧
      (∀ b, M.Indep (R b ∪ K b)) ∧
      (∀ b, M.closure (R b ∪ K b) =
        M.closure ((nominalPath M hE κ D C h (b.val.val - 2) ∪
          lowerCompetition M hE κ D C T b.val.val h) ∪
          (nominalLayerSet M hE κ D C h (U : Set α) ε b \ O))) ∧
      (∑ b, (K b).ncard =
        nominalRankStatistic M hE κ D C T h (U : Set α) O ε) := by
  classical
  let A : ParityWindow (activation h) ε → Set α := fun b =>
    nominalPath M hE κ D C h (b.val.val - 2) ∪
      lowerCompetition M hE κ D C T b.val.val h
  let S : ParityWindow (activation h) ε → Set α := fun b =>
    nominalLayerSet M hE κ D C h (U : Set α) ε b \ O
  have hchoice (b : ParityWindow (activation h) ε) :
      ∃ R K : Set α, M.IsBasis R (A b) ∧ K ⊆ S b \ M.closure (A b) ∧
        M.Indep (R ∪ K) ∧ M.closure (R ∪ K) = M.closure (A b ∪ S b) ∧
        K.ncard = conditionalRank M (S b) (A b) := by
    simpa [A, S] using exists_independent_closure_witness M hE (A b) (S b)
  choose R K hR hK hInd hSpan hCard using hchoice
  refine ⟨R, K, hR, hK, hInd, hSpan, ?_⟩
  unfold nominalRankStatistic
  apply Finset.sum_congr rfl
  intro b hb
  exact hCard b

/-- The sum of finite matroid ranks of the independent nominal generators is exactly the
nominal conditional-rank statistic. The combined independent extension in each layer implies
independence of its generator subset. -/
theorem nominal_generator_rank_sum
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U : Finset α) (O : Set α) (ε : Fin 2) :
    ∃ K : ParityWindow (activation h) ε → Set α,
      (∀ b, M.Indep (K b)) ∧
      (∑ b, ((M.eRk (K b)).toNat : ℤ)) =
        (nominalRankStatistic M hE κ D C T h (U : Set α) O ε : ℤ) := by
  obtain ⟨_, K, _, _, hInd, _, hcard⟩ :=
    nominal_independent_generators M hE κ D C T h U O ε
  have hK : ∀ b, M.Indep (K b) := by
    intro b
    apply (hInd b).subset
    intro x hx
    exact Or.inr hx
  refine ⟨K, hK, ?_⟩
  have hsum : (∑ b, (M.eRk (K b)).toNat) = ∑ b, (K b).ncard := by
    apply Finset.sum_congr rfl
    intro b _
    simp [Set.ncard_def, (hK b).eRk_eq_encard]
  exact_mod_cast hsum.trans hcard

/-- The independent layer generators can be collected without loss into an exact-cardinality
subset of the unobserved universe. Unlike arbitrary rank witnesses, this union has an explicit
independent extension in each layer. -/
theorem nominal_independent_generator_union
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U : Finset α) (O : Set α) (ε : Fin 2) :
    ∃ R K : ParityWindow (activation h) ε → Set α,
      (∀ b, M.IsBasis (R b)
        (nominalPath M hE κ D C h (b.val.val - 2) ∪
          lowerCompetition M hE κ D C T b.val.val h)) ∧
      (∀ b, K b ⊆
        (nominalLayerSet M hE κ D C h (U : Set α) ε b \ O) \
          M.closure (nominalPath M hE κ D C h (b.val.val - 2) ∪
            lowerCompetition M hE κ D C T b.val.val h)) ∧
      (∀ b, M.Indep (R b ∪ K b)) ∧
      ∃ Z : Finset α, (Z : Set α) = ⋃ b, K b ∧ Z ⊆ U ∧
        Disjoint (Z : Set α) O ∧
        Z.card = nominalRankStatistic M hE κ D C T h (U : Set α) O ε := by
  classical
  obtain ⟨R, K, hR, hK, hInd, _, hcard⟩ :=
    nominal_independent_generators M hE κ D C T h U O ε
  let Z : Finset α := (Set.toFinite (⋃ b, K b)).toFinset
  have hZ : (Z : Set α) = ⋃ b, K b := by
    simp [Z]
  have hd : Pairwise (fun b c => Disjoint (K b) (K c)) := by
    intro b c hbc
    apply (nominalLayerSet_disjoint M hE κ D C h (U : Set α) ε hbc).mono
    · intro e he
      exact (hK b he).1.1
    · intro e he
      exact (hK c he).1.1
  have hsum : (∑ b, (K b).ncard) =
      nominalRankStatistic M hE κ D C T h (U : Set α) O ε := hcard
  have hunion : (⋃ b, K b).ncard = ∑ b, (K b).ncard := by
    simpa only [finsum_eq_sum_of_fintype] using
      Set.ncard_iUnion_of_finite (fun b => Set.toFinite (K b)) hd
  have hZcard : Z.card = nominalRankStatistic M hE κ D C T h (U : Set α) O ε := by
    have hZcard' : Z.card = (⋃ b, K b).ncard := by
      simpa [Z] using (Set.ncard_eq_toFinset_card' (⋃ b, K b)).symm
    rw [hZcard', hunion, hsum]
  refine ⟨R, K, hR, hK, hInd, Z, hZ, ?_, ?_, hZcard⟩
  · intro e he
    have he' : e ∈ (Z : Set α) := Finset.mem_coe.mpr he
    rw [hZ] at he'
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp he'
    exact (nominalLayerSet_subset M hE κ D C h (U : Set α) ε b) ((hK b hb).1.1)
  · apply Set.disjoint_left.mpr
    intro e he hO
    have he' : e ∈ (Z : Set α) := Finset.mem_coe.mpr he
    rw [hZ] at he'
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp he'
    exact (hK b hb).1.2 hO

/-- The nominal conditional-rank charge cannot exceed the number of available labels outside
an excluded set. This follows from the exact-cardinality generator union, not from an
independence assumption across layers. -/
theorem nominalRankStatistic_le_unexcluded_card
    {α : Type*} [Fintype α] (O : Set α) [DecidablePred (fun e : α => e ∉ O)]
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ) (U : Finset α) (ε : Fin 2) :
    nominalRankStatistic M hE κ D C T h (U : Set α) O ε ≤
      (U.filter (fun e => e ∉ O)).card := by
  classical
  obtain ⟨_, _, _, _, _, Z, _, hZU, hZO, hcard⟩ :=
    nominal_independent_generator_union M hE κ D C T h U O ε
  have hsub : Z ⊆ U.filter (fun e => e ∉ O) := by
    intro e he
    apply Finset.mem_filter.mpr
    refine ⟨hZU he, ?_⟩
    intro heO
    exact (Set.disjoint_left.mp hZO (Finset.mem_coe.mpr he)) heO
  rw [← hcard]
  exact Finset.card_le_card hsub

end TightCorner


