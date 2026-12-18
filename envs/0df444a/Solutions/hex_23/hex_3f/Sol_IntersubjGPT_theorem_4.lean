-- Prove2me | solution 1 for IntersubjGPT.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:53:36.802558+00:00
-- url     : https://prove2.me/submissions/e288f2af-1178-4591-a682-511f41600e26

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Theorems.hex_9c.hex_0c.Thm_IntersubjGPT_proposition_S_4
import Theorems.hex_32.hex_52.Thm_IntersubjGPT_lemma_6

open IntersubjGPT
/-- Theorem 4 (p. 4). A finite-dimensional system is classical (its state space is a simplex) if
and only if every intersubjective measurement on it is completely intersubjective. -/
theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Sys : GPTSystem E) :
    IsClassical Sys.S ↔
      ∀ (X : Type) [Fintype X] (A : X → Sys.S → ℝ), A ∈ Meas (effects Sys.S) 1 X →
        IsIntersubjective (effects Sys.S) 1 A → IsCompletelyIntersubjective (effects Sys.S) 1 A := by
  constructor
  · intro hcl X _ A hA hIS
    have h := proposition_S_4 Sys hcl A hA 1
    exact h.2.2 (h.1.1 hIS)
  · intro h
    by_contra hncl
    obtain ⟨A, hA, hIS, hnCIS⟩ := lemma_6 Sys hncl
    exact hnCIS (h (Fin 3) A hA hIS)
