-- Prove2me | Definitions.hex_8f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DropColsInsB
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DropColsInsB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:33:59.535569+00:00
-- url     : https://prove2.me/theorems/8f2e6a09-6ef8-58e9-9261-15bb91170601
-- title:
--   Drop Cols Ins B
-- statement:
--   Definitions and structural lemmas for Drop Cols Ins B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DropColsInsB.lean

import Mathlib
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColIns
open GlobalTheory.StdPairLoc
variable {R : Type} {a b : ℕ}
def keptCol (a b : ℕ) (j : Fin (a + b)) : Fin (a + (b + 2)) :=
  ⟨if j.1 < a then j.1 else j.1 + 1, by split_ifs <;> omega⟩
def newCol (a b : ℕ) : Fin (a + (b + 2)) := ⟨a, by omega⟩
def lastCol (a b : ℕ) : Fin (a + (b + 2)) := ⟨a + b + 1, by omega⟩
def dropCols (X : Matrix (Fin a) (Fin (a + (b + 2))) R) : Matrix (Fin a) (Fin (a + b)) R :=
  fun i j => X i (keptCol a b j)
def colA (X : Matrix (Fin a) (Fin (a + (b + 2))) R) : Fin a → R := fun i => X i (newCol a b)
def colS (X : Matrix (Fin a) (Fin (a + (b + 2))) R) : Fin a → R := fun i => X i (lastCol a b)
section Zero
variable [Zero R]
end Zero
end GlobalTheory.ColIns
end


