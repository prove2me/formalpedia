-- Prove2me | Definitions.hex_61.hex_6e.Def_VSubmissionOAICombinatoricsProgressionColoringEligibleOuterColoring
-- name    : VSubmissionOAICombinatoricsProgressionColoringEligibleOuterColoring
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:04:35.339461+00:00
-- url     : https://prove2.me/theorems/616e2b33-b000-5977-a2a7-8c17c168e8fb
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.EligibleOuterColoring
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.EligibleOuterColoring` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_6d.hex_9b.Def_VSubmissionOAICombinatoricsProgressionColoringOuterPatternColoring
import Definitions.hex_2a.hex_de.Def_VSubmissionOAICombinatoricsProgressionColoringEligiblePatternTests
import Definitions.hex_06.hex_c8.Def_VSubmissionOAICombinatoricsProgressionColoringOuterBalanced

namespace OAI

/-!
# Outer coloring of the actual eligible geometric patterns

The event indices contain exactly a period and a literal `(step, word)` pair.
Existential real realizations of one word do not increase its event count.
-/

namespace QuantitativeVanDerWaerden

open scoped BigOperators

theorem recordedWord_coloredPositions_eq {D h : ℕ}
    (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh) (eta : ℝ)
    (R : AnchoredPatterns.Realization D) (lambda : ℕ) (t : Fin D → Fin h)
    (color : FullLabel D (Fin n) A.Label → Bool) (b : Bool) :
    RecordedSupport.coloredPositions
        (AnchoredPatterns.recordedWord n hn A eta R lambda t) color b =
      (AnchoredPatterns.regularPositions eta R lambda t).filter
        (fun z => color (AnchoredPatterns.fullLabel n hn A R lambda t z) = b) := by
  classical
  ext z
  simp only [RecordedSupport.mem_coloredPositions,
    AnchoredPatterns.recordedWord_eq_some_iff, Finset.mem_filter,
    AnchoredPatterns.regularPositions, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨beta, ⟨hz, hbeta⟩, hb⟩
    exact ⟨hz, by simpa only [hbeta] using hb⟩
  · rintro ⟨hz, hb⟩
    exact ⟨_, ⟨hz, rfl⟩, hb⟩

theorem exists_outer_coloring_of_eligible_counts
    {D k : ℕ} (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh) (eta : ℝ) (lambda : ℕ)
    (M : ℕ) (hM : 0 < M) (hMk : M ≤ k)
    (words : Finset (Fin k → FullLabel D (Fin n) A.Label))
    (periods : Finset ℕ) (countBound : ℕ → ℕ)
    (hrow : (100 : ℝ) ≤ (M : ℝ) / 10 - 1)
    (hperiodLower : ∀ h ∈ periods, 200 ≤ h)
    (hthrough : ∀ h ∈ periods, ∀ beta : FullLabel D (Fin n) A.Label,
      (AnchoredPatterns.through (h := h) n hn A eta lambda beta).card ≤ countBound h)
    (hbudget : ((k * words.card : ℕ) : ℝ) * Real.exp (-((M : ℝ) / 10 - 1) / 32) +
      (∑ h ∈ periods, (countBound h : ℝ) * Real.exp (-(h : ℝ) / 64)) ≤ 1 / 500) :
    ∃ color : FullLabel D (Fin n) A.Label → Bool,
      (∀ word ∈ words, k ≤ 10 * (OuterWordTests.lightPositions M word).card → ∀ b,
        (OuterWordTests.lightPositions M word).card ≤
          4 * ((OuterWordTests.lightPositions M word).filter
            fun j => color (word j) = b).card) ∧
      (∀ h ∈ periods, ∀ t : Fin D → Fin h, ∀ R : AnchoredPatterns.Realization D,
        AnchoredPatterns.EligibleRealization n hn A eta lambda t R → ∀ b,
          (AnchoredPatterns.regularPositions eta R lambda t).card ≤
            4 * ((AnchoredPatterns.regularPositions eta R lambda t).filter
              fun z => color (AnchoredPatterns.fullLabel n hn A R lambda t z) = b).card) := by
  classical
  let I := EligiblePatternTests.TestIndex (D := D) n hn A eta lambda periods
  let period : I → ℕ := EligiblePatternTests.period
  let pattern : ∀ i : I, Fin (period i) → Option (FullLabel D (Fin n) A.Label) :=
    EligiblePatternTests.word
  have hcount : ∀ beta h,
      (Finset.univ.filter (fun i : I =>
        (∃ j, pattern i j = some beta) ∧ period i = h)).card ≤ countBound h := by
    intro beta h
    simpa only [EligiblePatternTests.mem_support] using
      EligiblePatternTests.incident_card_le_of_through countBound hthrough beta h
  obtain ⟨color, hglobal, hlocal⟩ := exists_outer_word_pattern_coloring M hM hMk words
    period pattern periods countBound hrow EligiblePatternTests.period_mem
    (fun i => hperiodLower (period i) (EligiblePatternTests.period_mem i))
    EligiblePatternTests.word_labelsInjective EligiblePatternTests.word_regular_many
    hcount hbudget
  refine ⟨color, hglobal, ?_⟩
  intro h hh t R hR b
  let p := AnchoredPatterns.recordedWord n hn A eta R lambda t
  have hp : (t, p) ∈ AnchoredPatterns.eligiblePairs n hn A eta lambda := by
    exact (AnchoredPatterns.mem_eligiblePairs n hn A eta lambda (t, p)).mpr ⟨R, hR, rfl⟩
  let i : I := ⟨⟨h, hh⟩, ⟨(t, p), hp⟩⟩
  have hi := hlocal i b
  change (RecordedSupport.regularPositions p).card ≤
    4 * (RecordedSupport.coloredPositions p color b).card at hi
  simpa only [p, AnchoredPatterns.recordedWord_regularPositions_eq,
    recordedWord_coloredPositions_eq] using hi

/-- Actual eligible patterns obey the anchored count theorem, so outer
selection requires only its explicit numerical incident-weight budget. -/
theorem exists_outer_balanced {D k : ℕ} (n : ℕ) (hn : 0 < n)
    (A : AdaptiveMesh) (lambda M : ℕ) (hD : 0 < D) (hM : 0 < M) (hMk : M ≤ k)
    (words : Finset (Fin k → FullLabel D (Fin n) A.Label)) (periods : Finset ℕ)
    (hrow : (100 : ℝ) ≤ (M : ℝ) / 10 - 1)
    (hperiodLower : ∀ h ∈ periods, 200 ≤ h)
    (hbudget : ((k * words.card : ℕ) : ℝ) * Real.exp (-((M : ℝ) / 10 - 1) / 32) +
      (∑ h ∈ periods, (((16005 * D * h) ^ (14 * D) : ℕ) : ℝ) *
        Real.exp (-(h : ℝ) / 64)) ≤ 1 / 500) :
    ∃ color : FullLabel D (Fin n) A.Label → Bool,
      OuterBalanced n hn A (1 / (1000 * (D : ℝ))) lambda M words periods color := by
  classical
  have hthrough : ∀ h ∈ periods, ∀ beta : FullLabel D (Fin n) A.Label,
      (AnchoredPatterns.through (h := h) n hn A (1 / (1000 * (D : ℝ))) lambda beta).card ≤
        (16005 * D * h) ^ (14 * D) := by
    intro h hh beta
    exact AnchoredPatterns.card_through_le n hn A lambda beta hD
      (lt_of_lt_of_le (by decide : 0 < 200) (hperiodLower h hh))
  obtain ⟨color, hglobal, hlocal⟩ := exists_outer_coloring_of_eligible_counts
    n hn A (1 / (1000 * (D : ℝ))) lambda M hM hMk words periods
    (fun h => (16005 * D * h) ^ (14 * D)) hrow hperiodLower hthrough hbudget
  exact ⟨color, ⟨hglobal, hlocal⟩⟩


theorem exists_outer_balanced_10000 {D k : ℕ} (n : ℕ) (hn : 0 < n)
    (A : AdaptiveMesh) (lambda M : ℕ) (hD : 0 < D) (hM : 0 < M) (hMk : M ≤ k)
    (words : Finset (Fin k → FullLabel D (Fin n) A.Label)) (periods : Finset ℕ)
    (hrow : (100 : ℝ) ≤ (M : ℝ) / 10 - 1)
    (hperiodLower : ∀ h ∈ periods, 200 ≤ h)
    (hbudget : ((k * words.card : ℕ) : ℝ) * Real.exp (-((M : ℝ) / 10 - 1) / 32) +
      (∑ h ∈ periods, (((160005 * D * h) ^ (14 * D) : ℕ) : ℝ) *
        Real.exp (-(h : ℝ) / 64)) ≤ 1 / 500) :
    ∃ color : FullLabel D (Fin n) A.Label → Bool,
      OuterBalanced n hn A (1 / (10000 * (D : ℝ))) lambda M words periods color := by
  classical
  have hthrough : ∀ h ∈ periods, ∀ beta : FullLabel D (Fin n) A.Label,
      (AnchoredPatterns.through (h := h) n hn A (1 / (10000 * (D : ℝ))) lambda beta).card ≤
        (160005 * D * h) ^ (14 * D) := by
    intro h hh beta
    exact AnchoredPatterns.card_through_le_10000 n hn A lambda beta hD
      (lt_of_lt_of_le (by decide : 0 < 200) (hperiodLower h hh))
  obtain ⟨color, hglobal, hlocal⟩ := exists_outer_coloring_of_eligible_counts
    n hn A (1 / (10000 * (D : ℝ))) lambda M hM hMk words periods
    (fun h => (160005 * D * h) ^ (14 * D)) hrow hperiodLower hthrough hbudget
  exact ⟨color, ⟨hglobal, hlocal⟩⟩


theorem exists_outer_balanced_100000 {D k : ℕ} (n : ℕ) (hn : 0 < n)
    (A : AdaptiveMesh) (lambda M : ℕ) (hD : 0 < D) (hM : 0 < M) (hMk : M ≤ k)
    (words : Finset (Fin k → FullLabel D (Fin n) A.Label)) (periods : Finset ℕ)
    (hrow : (100 : ℝ) ≤ (M : ℝ) / 10 - 1)
    (hperiodLower : ∀ h ∈ periods, 200 ≤ h)
    (hbudget : ((k * words.card : ℕ) : ℝ) * Real.exp (-((M : ℝ) / 10 - 1) / 32) +
      (∑ h ∈ periods, (((1600005 * D * h) ^ (14 * D) : ℕ) : ℝ) *
        Real.exp (-(h : ℝ) / 64)) ≤ 1 / 500) :
    ∃ color : FullLabel D (Fin n) A.Label → Bool,
      OuterBalanced n hn A (1 / (100000 * (D : ℝ))) lambda M words periods color := by
  classical
  have hthrough : ∀ h ∈ periods, ∀ beta : FullLabel D (Fin n) A.Label,
      (AnchoredPatterns.through (h := h) n hn A (1 / (100000 * (D : ℝ))) lambda beta).card ≤
        (1600005 * D * h) ^ (14 * D) := by
    intro h hh beta
    exact AnchoredPatterns.card_through_le_100000 n hn A lambda beta hD
      (lt_of_lt_of_le (by decide : 0 < 200) (hperiodLower h hh))
  obtain ⟨color, hglobal, hlocal⟩ := exists_outer_coloring_of_eligible_counts
    n hn A (1 / (100000 * (D : ℝ))) lambda M hM hMk words periods
    (fun h => (1600005 * D * h) ^ (14 * D)) hrow hperiodLower hthrough hbudget
  exact ⟨color, ⟨hglobal, hlocal⟩⟩

theorem exists_outer_balanced_1000000 {D k : ℕ} (n : ℕ) (hn : 0 < n)
    (A : AdaptiveMesh) (lambda M : ℕ) (hD : 0 < D) (hM : 0 < M) (hMk : M ≤ k)
    (words : Finset (Fin k → FullLabel D (Fin n) A.Label)) (periods : Finset ℕ)
    (hrow : (100 : ℝ) ≤ (M : ℝ) / 10 - 1)
    (hperiodLower : ∀ h ∈ periods, 200 ≤ h)
    (hbudget : ((k * words.card : ℕ) : ℝ) * Real.exp (-((M : ℝ) / 10 - 1) / 32) +
      (∑ h ∈ periods, (((16000005 * D * h) ^ (14 * D) : ℕ) : ℝ) *
        Real.exp (-(h : ℝ) / 64)) ≤ 1 / 500) :
    ∃ color : FullLabel D (Fin n) A.Label → Bool,
      OuterBalanced n hn A (1 / (1000000 * (D : ℝ))) lambda M words periods color := by
  classical
  have hthrough : ∀ h ∈ periods, ∀ beta : FullLabel D (Fin n) A.Label,
      (AnchoredPatterns.through (h := h) n hn A (1 / (1000000 * (D : ℝ))) lambda beta).card ≤
        (16000005 * D * h) ^ (14 * D) := by
    intro h hh beta
    exact AnchoredPatterns.card_through_le_1000000 n hn A lambda beta hD
      (lt_of_lt_of_le (by decide : 0 < 200) (hperiodLower h hh))
  obtain ⟨color, hglobal, hlocal⟩ := exists_outer_coloring_of_eligible_counts
    n hn A (1 / (1000000 * (D : ℝ))) lambda M hM hMk words periods
    (fun h => (16000005 * D * h) ^ (14 * D)) hrow hperiodLower hthrough hbudget
  exact ⟨color, ⟨hglobal, hlocal⟩⟩


theorem exists_outer_balanced_10000000 {D k : ℕ} (n : ℕ) (hn : 0 < n)
    (A : AdaptiveMesh) (lambda M : ℕ) (hD : 0 < D) (hM : 0 < M) (hMk : M ≤ k)
    (words : Finset (Fin k → FullLabel D (Fin n) A.Label)) (periods : Finset ℕ)
    (hrow : (100 : ℝ) ≤ (M : ℝ) / 10 - 1)
    (hperiodLower : ∀ h ∈ periods, 200 ≤ h)
    (hbudget : ((k * words.card : ℕ) : ℝ) * Real.exp (-((M : ℝ) / 10 - 1) / 32) +
      (∑ h ∈ periods, (((160000005 * D * h) ^ (14 * D) : ℕ) : ℝ) *
        Real.exp (-(h : ℝ) / 64)) ≤ 1 / 500) :
    ∃ color : FullLabel D (Fin n) A.Label → Bool,
      OuterBalanced n hn A (1 / (10000000 * (D : ℝ))) lambda M words periods color := by
  classical
  have hthrough : ∀ h ∈ periods, ∀ beta : FullLabel D (Fin n) A.Label,
      (AnchoredPatterns.through (h := h) n hn A (1 / (10000000 * (D : ℝ))) lambda beta).card ≤
        (160000005 * D * h) ^ (14 * D) := by
    intro h hh beta
    exact AnchoredPatterns.card_through_le_10000000 n hn A lambda beta hD
      (lt_of_lt_of_le (by decide : 0 < 200) (hperiodLower h hh))
  obtain ⟨color, hglobal, hlocal⟩ := exists_outer_coloring_of_eligible_counts
    n hn A (1 / (10000000 * (D : ℝ))) lambda M hM hMk words periods
    (fun h => (160000005 * D * h) ^ (14 * D)) hrow hperiodLower hthrough hbudget
  exact ⟨color, ⟨hglobal, hlocal⟩⟩



theorem exists_outer_balanced_100000000 {D k : ℕ} (n : ℕ) (hn : 0 < n)
    (A : AdaptiveMesh) (lambda M : ℕ) (hD : 0 < D) (hM : 0 < M) (hMk : M ≤ k)
    (words : Finset (Fin k → FullLabel D (Fin n) A.Label)) (periods : Finset ℕ)
    (hrow : (100 : ℝ) ≤ (M : ℝ) / 10 - 1)
    (hperiodLower : ∀ h ∈ periods, 200 ≤ h)
    (hbudget : ((k * words.card : ℕ) : ℝ) * Real.exp (-((M : ℝ) / 10 - 1) / 32) +
      (∑ h ∈ periods, (((1600000005 * D * h) ^ (14 * D) : ℕ) : ℝ) *
        Real.exp (-(h : ℝ) / 64)) ≤ 1 / 500) :
    ∃ color : FullLabel D (Fin n) A.Label → Bool,
      OuterBalanced n hn A (1 / (100000000 * (D : ℝ))) lambda M words periods color := by
  classical
  have hthrough : ∀ h ∈ periods, ∀ beta : FullLabel D (Fin n) A.Label,
      (AnchoredPatterns.through (h := h) n hn A (1 / (100000000 * (D : ℝ))) lambda beta).card ≤
        (1600000005 * D * h) ^ (14 * D) := by
    intro h hh beta
    exact AnchoredPatterns.card_through_le_100000000 n hn A lambda beta hD
      (lt_of_lt_of_le (by decide : 0 < 200) (hperiodLower h hh))
  obtain ⟨color, hglobal, hlocal⟩ := exists_outer_coloring_of_eligible_counts
    n hn A (1 / (100000000 * (D : ℝ))) lambda M hM hMk words periods
    (fun h => (1600000005 * D * h) ^ (14 * D)) hrow hperiodLower hthrough hbudget
  exact ⟨color, ⟨hglobal, hlocal⟩⟩


theorem exists_outer_balanced_1000000000 {D k : ℕ} (n : ℕ) (hn : 0 < n)
    (A : AdaptiveMesh) (lambda M : ℕ) (hD : 0 < D) (hM : 0 < M) (hMk : M ≤ k)
    (words : Finset (Fin k → FullLabel D (Fin n) A.Label)) (periods : Finset ℕ)
    (hrow : (100 : ℝ) ≤ (M : ℝ) / 10 - 1)
    (hperiodLower : ∀ h ∈ periods, 200 ≤ h)
    (hbudget : ((k * words.card : ℕ) : ℝ) * Real.exp (-((M : ℝ) / 10 - 1) / 32) +
      (∑ h ∈ periods, (((16000000005 * D * h) ^ (14 * D) : ℕ) : ℝ) *
        Real.exp (-(h : ℝ) / 64)) ≤ 1 / 500) :
    ∃ color : FullLabel D (Fin n) A.Label → Bool,
      OuterBalanced n hn A (1 / (1000000000 * (D : ℝ))) lambda M words periods color := by
  classical
  have hthrough : ∀ h ∈ periods, ∀ beta : FullLabel D (Fin n) A.Label,
      (AnchoredPatterns.through (h := h) n hn A (1 / (1000000000 * (D : ℝ))) lambda beta).card ≤
        (16000000005 * D * h) ^ (14 * D) := by
    intro h hh beta
    exact AnchoredPatterns.card_through_le_1000000000 n hn A lambda beta hD
      (lt_of_lt_of_le (by decide : 0 < 200) (hperiodLower h hh))
  obtain ⟨color, hglobal, hlocal⟩ := exists_outer_coloring_of_eligible_counts
    n hn A (1 / (1000000000 * (D : ℝ))) lambda M hM hMk words periods
    (fun h => (16000000005 * D * h) ^ (14 * D)) hrow hperiodLower hthrough hbudget
  exact ⟨color, ⟨hglobal, hlocal⟩⟩

end QuantitativeVanDerWaerden

end OAI


