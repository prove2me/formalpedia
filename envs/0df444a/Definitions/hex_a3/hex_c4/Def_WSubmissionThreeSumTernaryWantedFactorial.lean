-- Prove2me | Definitions.hex_a3.hex_c4.Def_WSubmissionThreeSumTernaryWantedFactorial
-- name    : WSubmissionThreeSumTernaryWantedFactorial
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:03:58.099254+00:00
-- url     : https://prove2.me/theorems/a3c4be77-6cfb-5ddd-af7a-6b4062fe180a
-- title:
--   W module Submission.ThreeSum.TernaryWantedFactorial
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_2c.hex_fa.Def_WSubmissionThreeSumTernaryConvolution
import Definitions.hex_94.hex_b2.Def_WSubmissionThreeSumTernaryBankEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

noncomputable section
namespace ThreeSum.TernaryWantedFactorial
open TernaryJointType
set_option maxHeartbeats 1000000

def listFactorial (xs : List ℕ) : ℤ := (xs.map fun d => (d.factorial : ℤ)).prod

theorem listFactorial_append (xs ys : List ℕ) :
    listFactorial (xs++ys)=listFactorial xs*listFactorial ys := by
  simp [listFactorial]

theorem listFactorial_word {L : ℕ} (w : TritWord L) :
    listFactorial (TernaryBankEnumeration.wordList w)=TernaryConvolution.factorial w := by
  simp [listFactorial,TernaryBankEnumeration.wordList,TernaryConvolution.factorial,
    Fin.prod_ofFn,Function.comp_def]

theorem typed_blocks_factorial {L : ℕ} (π : DigitType) (qs : List (TritWord L))
    (hq : ∀ q∈qs, HasType q π) :
    listFactorial (qs.flatMap TernaryBankEnumeration.wordList)=(2 : ℤ)^(qs.length*π 2) := by
  induction qs with
  | nil => simp [listFactorial]
  | cons q qs ih =>
    have hq0 := hq q (by simp)
    have hqs : ∀ q∈qs, HasType q π := by intro r hr; exact hq r (by simp [hr])
    simp only [List.flatMap_cons,listFactorial_append,listFactorial_word,
      TernaryConvolution.factorial_eq_power_two,hq0 2,ih hqs,List.length_cons]
    rw [Nat.add_mul,one_mul,pow_add]
    ring

theorem factorial_of_canonical_blocks {N L : ℕ} (Q : TritWord N) (π : DigitType)
    (qs : List (TritWord L)) (hq : ∀ q∈qs, HasType q π)
    (hword : TernaryBankEnumeration.wordList Q=qs.reverse.flatMap TernaryBankEnumeration.wordList) :
    TernaryConvolution.factorial Q=(2 : ℤ)^(qs.length*π 2) := by
  rw [← listFactorial_word,hword]
  have hh := typed_blocks_factorial π qs.reverse (by
    intro q hq'; exact hq q (List.mem_reverse.mp hq'))
  simpa using hh

end ThreeSum.TernaryWantedFactorial
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


