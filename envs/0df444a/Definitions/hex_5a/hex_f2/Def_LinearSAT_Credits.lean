-- Prove2me | Definitions.hex_5a.hex_f2.Def_LinearSAT_Credits
-- name    : LinearSAT_Credits
-- status  : Definition
-- author  : @kaoru123XD
-- created : 2026-12-19T01:05:27.609259+00:00
-- url     : https://prove2.me/theorems/5af2b33e-3fe5-5408-af0b-70ca8c5afb1f
-- title:
--   An invariant and an instruction budget for a deterministic program
-- statement:
--   Fix a legal machine $M$ and a language $L$. A linear account supplies an integer $C>0$ and, for each input $x$, an invariant $I_x$ and a natural-number budget $q_x$ on states of the prescribed word width. At the initial state $s_0$ require
--
--   $$
--   I_x(s_0)\ \land\ q_x(s_0)\le C(|x|+1).
--   $$
--
--   At every state $s$ satisfying $I_x$, the budget must be positive. A halt with verdict $b$ must satisfy $b=1\iff x\in L$. An ordinary transition to $s'$ must satisfy $I_x(s')$ and $q_x(s')<q_x(s)$. A random draw is impossible.
--
--   These are local proof obligations, including a cost for the last instruction. The invariant and budget are mathematical annotations. The program receives neither as input.
-- source:
--   Mission proof interface for instruction accounting, Research target 5. The step relation is from Václav Rozhoň, TCS500 Atlas, edition 59bcdc22, Group A, RAM.lean, AtlasA.RAM.BF, BF.enc, BF.val, restricted, step, packed and run. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean

import Definitions.hex_c3.hex_49.Def_LinearSAT_Core

namespace LinearSAT
open AtlasA AtlasA.RAM

structure LinearAccount (M : Machine) (L : Lang) where
  C : Nat
  positive : 0 < C
  inv : (x : Bits) → State (M.width x) → Prop
  credit : (x : Bits) → State (M.width x) → Nat
  initial : ∀ x, inv x (M.start x) ∧ credit x (M.start x) ≤ C * (x.length + 1)
  progress : ∀ x s, inv x s → 0 < credit x s ∧
    match step M.prog s with
    | .halt b => b = true ↔ L x
    | .go u => inv x u ∧ credit x u < credit x s
    | .draw _ => False

end LinearSAT


