-- Prove2me | Definitions.hex_a5.hex_dd.Def_LambdaEval_Complexity
-- name    : LambdaEval_Complexity
-- status  : Definition
-- author  : @LeeeeT
-- created : 2026-12-11T14:02:08.956501+00:00
-- url     : https://prove2.me/theorems/a5ddde3d-4f01-5b26-a284-b95ec82f3395
-- title:
--   Turing-machine evaluation of $\lambda$-terms within a time budget
-- statement:
--   This definition fixes what it means for one Turing machine to evaluate λ-terms within a time budget.
--
--   1. A **binary machine** $M$ is a Mathlib finite multi-stack Turing machine together with bijections between its input and output alphabets and the booleans (`Turing.TM2ComputableAux Bool Bool`).
--   2. $M$ **outputs $w'$ on $w$ within $n$ steps** if, started with $w$ on its input stack, all other stacks empty and its initial internal state, it reaches in at most $n$ steps the halted configuration with $w'$ on its output stack, all other stacks empty and its initial internal state.
--   3. A **budget** is a relation $b(t, \mathit{nf}, n)$ between an input term, an output term and a number of steps.
--   4. The budget $\mathrm{reductionCost}(R)$ holds for $(t, \mathit{nf}, n)$ when $t$ normalizes in some number $L$ of $R$-steps to $\mathit{nf}$ and
--   $$n = |\ulcorner t\urcorner| + L + |\ulcorner \mathit{nf}\urcorner|.$$
--   5. For a predicate $S$ on terms, the budget $\mathrm{fragment}(S)$ holds exactly when $S(t)$. It is combined with $\sqcap$, the pointwise conjunction of budgets.
--   6. For a polynomial $p \in \mathbb N[X]$, the budget $b.\mathrm{poly}(p)$ holds for $(t, \mathit{nf}, n)$ when $n = p(x)$ for some $x$ with $b(t, \mathit{nf}, x)$.
--   7. $\mathrm{LambdaEvalWithin}(b)$ holds if a single binary machine outputs $\ulcorner \mathit{nf}\urcorner$ on $\ulcorner t\urcorner$ within $n$ steps for every $(t, \mathit{nf}, n)$ satisfying $b$.
-- source:
--   Formalization written for this mission. EAL is the affine variant of elementary linear logic (Girard, Light linear logic, Inf. Comput. 143, 1998, https://doi.org/10.1006/inco.1998.2700). The typing rules are a Curry-style presentation intended to type the same pure terms as the natural-deduction system NEAL (Coppola, Dal Lago, Ronchi Della Rocca, Light logics and the call-by-value lambda calculus, LMCS 4(4:5), 2008, https://arxiv.org/abs/0809.0195, Section 3, Table 1), with an explicit box-depth bound. This correspondence is argued informally, not formalized.

import Mathlib.Computability.TuringMachine.Computable
import Definitions.hex_16.hex_8a.Def_LambdaEval_Reduction

namespace LambdaEval

/-- Multi-stack Turing machines over the binary alphabet, from Mathlib. -/
abbrev BinaryTM := Turing.TM2ComputableAux Bool Bool

/-- `M`, started on `input`, halts within at most `steps` steps with output `output`. -/
def OutputsIn (M : BinaryTM) (input output : List Bool) (steps : ℕ) : Prop :=
  Nonempty <|
    Turing.TM2OutputsInTime M.tm
      (input.map M.inputAlphabet.invFun)
      (some (output.map M.outputAlphabet.invFun))
      steps

/-- A time budget: `b t nf n` says that `n` steps must suffice to output `nf` on input `t`. -/
abbrev Bound := Term → Term → ℕ → Prop

/-- Budget equal to the cost of normalizing `t` to `nf` by `L` steps of `R`, plus the input and
output sizes. Every normalizing `R`-sequence gives a budget. -/
def Bound.reductionCost (R : Term → Term → Prop) : Bound :=
  fun t nf n => ∃ L, NormalizesIn R L t nf ∧ n = t.encode.length + L + nf.encode.length

/-- Holds exactly for terms in `S`. In `Bound.fragment S ⊓ b`, the time limit `b` is imposed
only on terms in `S`. -/
def Bound.fragment (S : Term → Prop) : Bound :=
  fun t _ _ => S t

/-- The budget `p(x)` for every budget `x` of `b`. -/
def Bound.poly (b : Bound) (p : Polynomial ℕ) : Bound :=
  fun t nf n => ∃ x, b t nf x ∧ n = p.eval x

/-- A single binary TM outputs the encoding of `nf` from the encoding of `t` within `n` steps
whenever `b t nf n`. -/
def LambdaEvalWithin (b : Bound) : Prop :=
  ∃ M : BinaryTM, ∀ t nf n, b t nf n → OutputsIn M t.encode nf.encode n

end LambdaEval


