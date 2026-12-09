-- Prove2me | solution 1 for QuantumInertia.thm6_polynomial_factorizations_in_Zx
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:34:53.600879+00:00
-- url     : https://prove2.me/submissions/38c099c8-e421-4585-a592-9591ba789fa0

import Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64

open QuantumInertia QuantumInertia.ZG

theorem solution :
    listEq intEq
      (polyMul [-1, 2, 1] [-2, 8, -4, -2, 1])
      [2, -12, 18, 2, -9, 0, 1] = true ∧
    listEq intEq
      (polyMul (polyMul [-1, 1] [-1, 2, 1]) [4, -7, 0, 1])
      [4, -19, 25, -2, -10, 1, 1] = true :=
  ⟨rfl, rfl⟩
