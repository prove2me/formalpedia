-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.one_bit_emulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:40:33.916227+00:00
-- url     : https://prove2.me/submissions/a589be9a-ccf7-40d0-9508-74dd660e5950

import Mathlib
import Definitions.hex_53.hex_f6.Def_GraphIsoTesting_FixedGraph_ParityGadget

open GraphIsoTesting.FixedGraph

theorem solution {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A)
    (query : GadgetVertex m k × Fin 13) :
    ∀ b : Fin m → Bit, gadgetOracle A h b query =
      match queryCoordinate A h query with
      | none => emulateAnswer A h query 0
      | some j => emulateAnswer A h query (b j) := by
  intro b
  obtain ⟨v, p⟩ := query
  rcases v with ((i | ⟨i, s⟩) | (j | ⟨j, a⟩))
  · simp [queryCoordinate, emulateAnswer, gadgetOracle]
  · by_cases hp : p.val < 12
    · simp [queryCoordinate, emulateAnswer, gadgetOracle, hp]
    · simp [queryCoordinate, emulateAnswer, gadgetOracle, hp]
  · simp [queryCoordinate, emulateAnswer, gadgetOracle]
  · by_cases hp : p.val < 3
    · simp [queryCoordinate, emulateAnswer, gadgetOracle, hp]
    · simp [queryCoordinate, emulateAnswer, gadgetOracle, hp]
