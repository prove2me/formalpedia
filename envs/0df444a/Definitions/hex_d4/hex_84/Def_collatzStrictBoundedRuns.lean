-- Prove2me | Definitions.hex_d4.hex_84.Def_collatzStrictBoundedRuns
-- name    : collatzStrictBoundedRuns
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T02:21:16.617154+00:00
-- url     : https://prove2.me/theorems/d4846bda-efd5-536a-aae4-3c7af3f654db
-- title:
--   Strict Collatz words over two guarded maps $A$, $B$: guards, success, word clock, and $A$-run count
-- statement:
--   Two guarded affine maps on $\mathbb{N}$ model blocks of the accelerated Collatz dynamics. The alphabet is $\{A,B\}$ with bit clocks $\kappa(A)=11$ and $\kappa(B)=16$ (`bitClock`), and with
--
--   $$A(x)=\Bigl\lfloor \tfrac{2187x+189}{2048}\Bigr\rfloor,\qquad B(x)=\Bigl\lfloor \tfrac{59049x+5103}{65536}\Bigr\rfloor$$
--
--   (`step`, with natural-number division, that is floor). A letter $a$ is *guarded* at $x$ (`Guard a x`) when $81x+7=2^{\kappa(a)}\,q$ with $q$ odd, i.e. $v_2(81x+7)=\kappa(a)$ exactly. A start value is *native* (`Native x`) when $x\equiv 9 \pmod{10}$. For a word $w=a_1\cdots a_m$ the predicate `Follows w x` says that every letter is guarded at the value reached by the preceding letters (`walk w x` is that value, the composite of the steps), and `Successful w x` means `Native x` together with `Follows w x`.
--
--   The *word clock* `wordClock w` is $\sum_i \kappa(a_i)$. `aRuns w` is the number of maximal runs of consecutive letters $A$ in $w$ (`aRunsFrom` carries a flag recording whether the previous letter was $A$). `logTwo x` is $\log x/\log 2$ for real $x$. All declarations live in the namespace `StrictBoundedRuns`.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunFull.lean, sha256 921e1b41769bed173e4ef85e6e4a120ed2ff37b1bfc3388982acdba54256be54 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

namespace StrictBoundedRuns

inductive Letter
  | A
  | B
  deriving DecidableEq

def bitClock : Letter → ℕ
  | .A => 11
  | .B => 16

def step : Letter → ℕ → ℕ
  | .A, x => (2187 * x + 189) / 2048
  | .B, x => (59049 * x + 5103) / 65536

def Native (x : ℕ) : Prop := x % 10 = 9

def Guard (a : Letter) (x : ℕ) : Prop :=
  ∃ q : ℕ, 81 * x + 7 = 2 ^ bitClock a * q ∧ q % 2 = 1

def walk : List Letter → ℕ → ℕ
  | [], x => x
  | a :: w, x => walk w (step a x)

def Follows : List Letter → ℕ → Prop
  | [], _ => True
  | a :: w, x => Guard a x ∧ Follows w (step a x)

def Successful (w : List Letter) (x : ℕ) : Prop :=
  Native x ∧ Follows w x

def logTwo (x : ℝ) : ℝ := Real.log x / Real.log 2

def wordClock : List Letter → ℕ
  | [] => 0
  | a :: w => bitClock a + wordClock w

def aRunsFrom : Bool → List Letter → ℕ
  | _, [] => 0
  | p, .A :: w => (if p then 0 else 1) + aRunsFrom true w
  | _, .B :: w => aRunsFrom false w

def aRuns (w : List Letter) : ℕ := aRunsFrom false w

end StrictBoundedRuns

end


