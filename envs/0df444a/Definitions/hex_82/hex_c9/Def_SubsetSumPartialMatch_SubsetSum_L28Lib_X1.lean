-- Prove2me | Definitions.hex_82.hex_c9.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_X1
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_X1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:56:00.305329+00:00
-- url     : https://prove2.me/theorems/82c9ae81-1d84-5376-95a3-2de2a3b261f2
-- title:
--   L28 library X1: one step of the epilogue copy loop
-- statement:
--   The straight-line body of the Lemma 2.8 epilogue copy loop (load a cell of a frame, store it to the output area, advance the two pointers), with its exact memory effect and cost bound.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_3e.hex_a7.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U1
section SProB1

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28
def epiBody : List Instr := [Instr.load 3 2, Instr.store 1 3, Instr.add 2 2 0, Instr.add 1 1 4]

theorem epiBody_exec (ω : ℕ → Bool) (c : Config) (A k K : ℕ) (h2 : c.mem 2 = (A : ℤ))
    (h1 : c.mem 1 = ((10 + k : ℕ) : ℤ)) (h0 : c.mem 0 = (K : ℤ)) (h4 : c.mem 4 = 1)
    (hA : 10 + k < A) :
    (execs epiBody ω c).mem = Function.update (Function.update (Function.update
      (Function.update c.mem 3 (c.mem A)) (10 + k) (c.mem A)) 2 ((A + K : ℕ) : ℤ)) 1
        ((10 + k + 1 : ℕ) : ℤ) ∧
    (execs epiBody ω c).coins = c.coins ∧
    (execs epiBody ω c).cost ≤ c.cost + 2 * wordLen ((A + K : ℕ) : ℤ) + 2 * wordLen (c.mem A) +
      2 * wordLen ((10 + k + 1 : ℕ) : ℤ) + wordLen (K : ℤ) + 300 := by
  have n2 : (2 : ℕ) ≠ 10 + k := by omega
  have n0 : (0 : ℕ) ≠ 10 + k := by omega
  have n1 : (1 : ℕ) ≠ 10 + k := by omega
  have n4 : (4 : ℕ) ≠ 10 + k := by omega
  have n3 : (3 : ℕ) ≠ 10 + k := by omega
  have nA3 : A ≠ 3 := by omega
  simp only [epiBody, execs_cons, execs_nil, exec, Config.write, h2, Int.natAbs_natCast]
  simp only [Function.update_self, Function.update_of_ne nA3]
  rw [Function.update_of_ne (show (1:ℕ) ≠ 3 by decide), h1, Int.natAbs_natCast,
    Function.update_of_ne n2, Function.update_of_ne (show (2:ℕ) ≠ 3 by decide), h2,
    Function.update_of_ne n0, Function.update_of_ne (show (0:ℕ) ≠ 3 by decide), h0,
    Function.update_of_ne (show (1:ℕ) ≠ 2 by decide), Function.update_of_ne n1,
    Function.update_of_ne (show (1:ℕ) ≠ 3 by decide), h1,
    Function.update_of_ne (show (4:ℕ) ≠ 2 by decide), Function.update_of_ne n4,
    Function.update_of_ne (show (4:ℕ) ≠ 3 by decide), h4]
  have e1 : (A : ℤ) + K = ((A + K : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((10 + k : ℕ) : ℤ) + 1 = ((10 + k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2]
  refine ⟨rfl, trivial, ?_⟩
  have := wl_nat_mono (show A ≤ A + K by omega)
  have := wl_nat_mono (show 10 + k ≤ 10 + k + 1 by omega)
  have := adr_small (k := 0) (by omega)
  have := adr_small (k := 1) (by omega)
  have := adr_small (k := 2) (by omega)
  have := adr_small (k := 3) (by omega)
  have := adr_small (k := 4) (by omega)
  have : wordLen (1 : ℤ) = 2 := wordLen_one
  omega

end L28
end SubsetSumPartialMatch.SubsetSum
end SProB1


