-- Prove2me | solution 1 for P03_FourPieceWitness
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:12:36.70009+00:00
-- url     : https://prove2.me/submissions/b54e2308-4527-40ac-9132-0a66bb0d37ee

import Definitions.hex_59.hex_df.Def_P03_FourPieceWitnessModel

namespace P03FourPieces

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem diagonalsZero : ∀ i : Fin 34,
    b0 i i = false ∧ b1 i i = false ∧ b2 i i = false ∧ b3 i i = false := by decide

theorem reconstruct : ∀ i j : Fin 34, b0 i j ^^ b1 i j ^^ b2 i j ^^ b3 i j = orig i j := by decide

end P03FourPieces

theorem solution : P03FourPieces.Statement :=
  ⟨P03FourPieces.diagonalsZero, P03FourPieces.reconstruct⟩
