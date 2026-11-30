-- Prove2me | Definitions.hex_33.hex_b3.Def_MarkovScattering_MollerKernel
-- name    : MarkovScattering_MollerKernel
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:25:08.768289+00:00
-- url     : https://prove2.me/theorems/33b33a45-d48c-57a0-8928-e199ab2b64e7
-- title:
--   Three-state kernel for a massless Møller return measurement
-- statement:
--   Defines the empty state and the two one-word states, the transition matrix for two channel rates, and the rational normalization $T$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/MollerChain.lean#L20-L49

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace MarkovScattering.MollerChain
inductive State
  | empty
  | word1
  | word2
  deriving DecidableEq

instance : Fintype State :=
  ⟨{State.empty, State.word1, State.word2}, fun x => by cases x <;> simp⟩

open State

/-- The kernel of Definition 1: `empty → word i` has mass `1/2`, `word i → empty` has mass
`y_i/(2C)`, `word i → word i` has the rest, every other entry is `0`. -/
noncomputable def Q (y1 y2 : ℝ) : State → State → ℝ
  | empty, word1 => 1 / 2
  | empty, word2 => 1 / 2
  | word1, empty => y1 / (2 * (y1 + y2))
  | word2, empty => y2 / (2 * (y1 + y2))
  | word1, word1 => 1 - y1 / (2 * (y1 + y2))
  | word2, word2 => 1 - y2 / (2 * (y1 + y2))
  | _, _ => 0

noncomputable def T (y1 y2 : ℝ) : ℝ := 1 + (y1 + y2) ^ 2 / (y1 * y2)
end MarkovScattering.MollerChain


