-- Prove2me | Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
-- name    : IPPComplexities_Unconditional_DiagLang
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:35:11.64469+00:00
-- url     : https://prove2.me/theorems/58dac0d7-4c6e-45a5-beca-77d3bc2d1c8a
-- title:
--   Counter programs and LOOP programs
-- statement:
--   Two small programming languages used to implement the decision procedure of the diagonal property on a Turing machine.
--
--   1. **Counter programs** (`WProg`): unary counters indexed by natural numbers and a read-once input stream of bits, with instructions `inc j`, `dec j` (truncated at $0$), `pop j` (consume the next input bit $b$ and add $2$ if $b$ holds, $1$ otherwise; no effect on empty input), `loop j p` (repeat $p$ while counter $j$ is nonzero) and sequencing. `WEval p c i c' i' t` is the big-step semantics: from counters $c$ and input $i$ the program terminates with counters $c'$, remaining input $i'$, after $t$ steps.
--
--   2. **LOOP programs** (`IProg`): natural-number variables with `zero`, `inc`, `dec`, `copy x y` ($x:=y$), `read x y` ($x:=$ input length, then $y:=$ little-endian index of the input), sequencing, bounded repetition `rep x p` (run $p$ as many times as the value of $x$ on entry) and the test `ifnz x p q`. Their semantics `exec` is a total function, and `cost` is a cost model bounding the number of counter-program steps needed to implement them, up to a constant factor.
--
--   These languages are intermediate layers between the decision procedure (a LOOP program) and the finite single-tape Turing machine required by the timed-decider definition.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (printed pp. 8–9) and Lemma 3.1 (p. 7)

import Definitions.hex_d1.hex_07.Def_IPPComplexities_Unconditional_DiagAlg

namespace IPPComplexities.Unconditional.Diag

/-- Counter programs: unary counters indexed by naturals and a read-once input stream. -/
inductive WProg where
  | inc : ℕ → WProg
  | dec : ℕ → WProg
  | pop : ℕ → WProg
  | loop : ℕ → WProg → WProg
  | seq : WProg → WProg → WProg

/-- Big-step semantics with step count.  `pop j` consumes the next input bit `b`
and adds `2` (if `b`) or `1` (if not) to counter `j`; on empty input it does nothing.
`loop j p` runs `p` while counter `j` is nonzero. -/
inductive WEval : WProg → (ℕ → ℕ) → List Bool → (ℕ → ℕ) → List Bool → ℕ → Prop where
  | inc (j : ℕ) (c : ℕ → ℕ) (i : List Bool) :
      WEval (.inc j) c i (Function.update c j (c j + 1)) i 1
  | dec (j : ℕ) (c : ℕ → ℕ) (i : List Bool) :
      WEval (.dec j) c i (Function.update c j (c j - 1)) i 1
  | popNil (j : ℕ) (c : ℕ → ℕ) : WEval (.pop j) c [] c [] 1
  | popCons (j : ℕ) (c : ℕ → ℕ) (b : Bool) (i : List Bool) :
      WEval (.pop j) c (b :: i) (Function.update c j (c j + if b then 2 else 1)) i 1
  | seq {p q : WProg} {c c' c'' : ℕ → ℕ} {i i' i'' : List Bool} {t t' : ℕ} :
      WEval p c i c' i' t → WEval q c' i' c'' i'' t' → WEval (.seq p q) c i c'' i'' (t + t' + 1)
  | loopZero {j : ℕ} {p : WProg} {c : ℕ → ℕ} {i : List Bool} :
      c j = 0 → WEval (.loop j p) c i c i 1
  | loopStep {j : ℕ} {p : WProg} {c c' c'' : ℕ → ℕ} {i i' i'' : List Bool} {t t' : ℕ} :
      c j ≠ 0 → WEval p c i c' i' t → WEval (.loop j p) c' i' c'' i'' t' →
      WEval (.loop j p) c i c'' i'' (t + t' + 1)

/-- LOOP-style programs over natural-number variables, with one input-reading instruction. -/
inductive IProg where
  | zero : ℕ → IProg
  | inc : ℕ → IProg
  | dec : ℕ → IProg
  /-- `copy x y` sets `x := y`. -/
  | copy : ℕ → ℕ → IProg
  /-- `read x y` sets `x :=` input length, then `y :=` its little-endian index, and empties the input. -/
  | read : ℕ → ℕ → IProg
  | seq : IProg → IProg → IProg
  /-- `rep x p` runs `p` as many times as the value of `x` on entry. -/
  | rep : ℕ → IProg → IProg
  /-- `ifnz x p q` runs `p` if `x ≠ 0`, else `q`. -/
  | ifnz : ℕ → IProg → IProg → IProg

abbrev IState := (ℕ → ℕ) × List Bool

/-- Functional semantics. -/
def IProg.exec : IProg → IState → IState
  | .zero x, s => (Function.update s.1 x 0, s.2)
  | .inc x, s => (Function.update s.1 x (s.1 x + 1), s.2)
  | .dec x, s => (Function.update s.1 x (s.1 x - 1), s.2)
  | .copy x y, s => (Function.update s.1 x (s.1 y), s.2)
  | .read x y, s => (Function.update (Function.update s.1 x s.2.length) y (idx s.2), [])
  | .seq p q, s => q.exec (p.exec s)
  | .rep x p, s => p.exec^[s.1 x] s
  | .ifnz x p q, s => if s.1 x ≠ 0 then p.exec s else q.exec s

/-- Cost model (an upper bound for the counter-program implementation, up to a constant). -/
def IProg.cost : IProg → IState → ℕ
  | .zero x, s => s.1 x + 1
  | .inc _, _ => 1
  | .dec _, _ => 1
  | .copy x y, s => s.1 x + s.1 y + 1
  | .read x y, s => s.1 x + s.1 y + (s.2.length + 1) * 2 ^ (s.2.length + 1)
  | .seq p q, s => p.cost s + q.cost (p.exec s) + 1
  | .rep x p, s => s.1 x + 1 + ∑ i ∈ Finset.range (s.1 x), p.cost (p.exec^[i] s)
  | .ifnz x p q, s => s.1 x + 1 + if s.1 x ≠ 0 then p.cost s else q.cost s

end IPPComplexities.Unconditional.Diag


