-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.process_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:17.760131+00:00
-- url     : https://prove2.me/submissions/d9a7e642-8854-4e40-beb4-1df6b687ec90

import Theorems.hex_e1.hex_44.Thm_EnumeratingComplexity224_Dichotomy_process_elementary
import Theorems.hex_d7.hex_37.Thm_EnumeratingComplexity224_Dichotomy_stageOutput_congr
import Theorems.hex_3c.hex_ab.Thm_EnumeratingComplexity224_Dichotomy_history_computable
import Theorems.hex_96.hex_94.Thm_EnumeratingComplexity224_Dichotomy_slow_machine
import Theorems.hex_5e.hex_89.Thm_EnumeratingComplexity224_Dichotomy_slow_measurable

open EnumeratingComplexity224.Dichotomy

theorem solution (m p : Machine) :
    (∀ (k l t : ℕ) (w : Tape),
      position (slowState m p k l t w) ⊆ stageOutput p [] [] w t) ∧
    (∀ (k l : ℕ) (w : Tape), Monotone (fun t => position (slowState m p k l t w))) ∧
    (∀ (k l : ℕ) (w : Tape), slowOutput m p k l w ⊆ enumerated p [] [] w) ∧
    (∀ (k l t : ℕ) (v w : Tape), tapePrefix v t = tapePrefix w t →
      stageOutput p [] [] v t = stageOutput p [] [] w t ∧
      slowState m p k l t v = slowState m p k l t w) ∧
    (∀ (k l t j : ℕ) (F : Finset ℕ), 1 ≤ t → j ≤ 2 ^ (k + 2) →
      let b := collectLoop p k t j (scatterTable m p l t (history m p k l (t - 1)))
      tapeMeasure {w | eligible p t F (tapePrefix w t, lookup (tapePrefix w t) b) = true} =
        ENNReal.ofReal ((batchCount p t F b : ℝ) / (2 : ℝ) ^ t)) ∧
    Computable (fun z : ℕ × ℕ × ℕ =>
      Encodable.encode (history m p z.1 z.2.1 z.2.2)) ∧
    (∃ q : Machine, ∀ (k l : ℕ) (w : Tape),
      enumerated q [] (pairInput k l) w = slowOutput m p k l w) ∧
    (∀ (k l : ℕ) (S : Set ℕ), MeasurableSet {w | slowOutput m p k l w = S}) ∧
    (∀ (k l t : ℕ) (F : Finset ℕ), 1 ≤ t →
      collectable p k t F (history m p k l t) = false) := by
  obtain ⟨h1, h2, h5, h9⟩ := process_elementary m p
  refine ⟨h1, h2, ?_, ?_, fun k l t j F ht _ => h5 k l t j F ht, history_computable m p,
    slow_machine m p, (slow_measurable m p).1, h9⟩
  · intro k l w n hn
    obtain ⟨t, ht⟩ := hn
    exact ⟨t, h1 k l t w ht⟩
  · intro k l t v w h
    refine ⟨stageOutput_congr p [] [] v w t ?_, ?_⟩
    · intro i hi
      have := congrArg (fun u : Word => u[i]?) h
      simpa [tapePrefix, hi] using this
    · unfold slowState
      rw [h]
