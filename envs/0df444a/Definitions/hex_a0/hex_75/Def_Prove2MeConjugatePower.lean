-- Prove2me | Definitions.hex_a0.hex_75.Def_Prove2MeConjugatePower
-- name    : Prove2MeConjugatePower
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-02T05:03:17.618193+00:00
-- url     : https://prove2.me/theorems/a0757c98-99e4-5ff4-9be1-5a59a9086f54
-- title:
--   Féray’s conjugate-power word mixes to a uniform permutation — definitions
-- statement:
--   The word is the ordered product σ τ σ² τ². Its finite probability mass at a permutation counts the ordered pairs yielding that permutation, divided by the squared group size. Total variation is half the sum of the absolute deviations from uniform mass. Cycle lengths count every label in the orbit, including fixed points. Rank the cycle lengths with multiplicity and pad with zeros. The comparison law ranks stick lengths from independent uniform fractions of the remaining stick.
-- source:
--   Valentin Féray, Words in random permutations, Oberwolfach Report 2/2026, Problem 5, pp. 146–147, https://ems.press/content/serial-article-files/53596?nt=1#page=66

import Mathlib

namespace Prove2MeConjugatePower

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def word {n : ℕ} (σ τ : Perm n) : Perm n := σ * τ * σ^2 * τ^2

noncomputable def wordMass (n : ℕ) (π : Perm n) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Perm n × Perm n)).filter
    (fun p => word p.1 p.2 = π)).card : ℝ) / (Fintype.card (Perm n) : ℝ)^2

noncomputable def wordTV (n : ℕ) : ℝ :=
  (∑ π : Perm n, |wordMass n π - 1 / (Fintype.card (Perm n) : ℝ)|) / 2


noncomputable def cycleLength {n : ℕ} (π : Perm n) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => π.SameCycle i j).card

noncomputable def markedCycleCDF (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact ∑ π : Perm (n+1),
    if (cycleLength π 0 : ℝ) / (n+1) ≤ x then wordMass (n+1) π else 0

noncomputable def rankedCycles (n : ℕ) (π : Perm (n+1)) (k : ℕ) : ℝ := by
  classical
  let reps : Finset (Fin (n+1)) := Finset.univ.filter
    (fun i => ∀ j, π.SameCycle i j → i ≤ j)
  let lengths := (reps.toList.map (cycleLength π)).mergeSort (· ≥ ·)
  exact (lengths[k]?.getD 0 : ℝ) / (n+1)

noncomputable def unitUniform : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc 0 1)

instance : MeasureTheory.IsProbabilityMeasure unitUniform :=
  ⟨by simp [unitUniform, Real.volume_Icc]⟩

noncomputable def stickWeights (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  u k * ∏ i ∈ Finset.range k, (1 - u i)

noncomputable def rankedSticks (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ ∃ I : Finset ℕ, I.card = k+1 ∧ ∀ i ∈ I, a ≤ stickWeights u i}

end Prove2MeConjugatePower


