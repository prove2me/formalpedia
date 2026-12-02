-- Prove2me | Definitions.hex_d9.hex_f9.Def_OAIMultitapeWeakETH
-- name    : OAIMultitapeWeakETH
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T21:58:04.741179+00:00
-- url     : https://prove2.me/theorems/d9f9a379-215a-545d-b7aa-cdd8ab17df75
-- title:
--   Variable-count Weak ETH for 3-SAT on multitape machines (OpenAI's integer-multiplication challenge)
-- statement:
--   The satisfiability definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/MultitapeWeakETH.lean` (openai/math, result family 379 (and 109)). The text of each definition is OpenAI's. The challenge's multitape machine (`FiniteMultiTapeMachine`, `MultiTapeHaltsIn`) and its CNF formulas and bit encoding are imported from the published `Def_DepthThree` and `Def_SubexponentialSAT`, which declare them identically.
--
--   The paper states the hypothesis on p. 1: “The assumption for the converse is variable-count Weak ETH. It says that for no fixed $0 < \delta < 1$ can a deterministic algorithm decide 3-SAT on $v$ variables in time $2^{O(v^{1-\delta})}$ times a polynomial in the input length [41, 52].”
--
--   **Formulas.** A CNF formula on $v$ variables is a finite set of clauses, each a finite set of literals; `Satisfiable F` says that some assignment satisfies every clause. `WidthAtMost 3 F` says every clause has at most three literals. The input to the machine is the bit string `encodeCNF F`: the number $v$ in unary, followed by the framed list of clauses, each the sorted list of its literal numbers ($2i+1$ for the positive literal on variable $i$, $2i$ for the negative one), the clauses in sorted order.
--
--   **Machines.** A `FiniteMultiTapeMachine` has finitely many tapes, a finite alphabet and finitely many states, one head per tape, and halts when no transition applies; its answer is the Boolean label of the halting state. `MultiTapeHaltsIn M w b t` says that $M$, started on input $w$, halts within $t$ steps with answer $b$.
--
--   **Power saving.** `PowerSavingDecision answer` says that there are $0<\eta<1$, natural numbers $C, d$ and one machine $M$ such that for every $v$ and every formula $F$ on $v$ variables of width at most 3, $M$ halts on `encodeCNF F` with the value `answer v F` within time $2^{C v^{1-\eta}} (1+v+L)^d$, where $L$ is the length of the encoding. Nothing is required on other inputs. `satAnswer` is the truth value of satisfiability, and `WeakETH` is the negation of `PowerSavingDecision satAnswer`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf, p. 1, §1 (variable-count Weak ETH); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean (result families 379 and 109), Apache License 2.0

import Definitions.hex_69.hex_93.Def_DepthThree
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT

namespace OAI.Algorithms.SubexponentialSAT.SAT

universe u

variable {V : Type u} [DecidableEq V]

def Satisfiable (F : CNF V) : Prop := ∃ a : Assignment V, F.eval a = true

end OAI.Algorithms.SubexponentialSAT.SAT

namespace OAI.Computability

namespace MultitapeWeakETH

open OAI.DepthThreeLowerBound OAI.Algorithms.SubexponentialSAT

def PowerSavingDecision (answer : ∀ v, SAT.CNF (Fin v) → Bool) : Prop :=
  ∃ (η : ℝ) (C d : ℕ) (M : FiniteMultiTapeMachine), 0 < η ∧ η < 1 ∧
    ∀ v (formula : SAT.CNF (Fin v)), SAT.WidthAtMost 3 formula →
      ∃ t : ℕ, MultiTapeHaltsIn M (Encoding.encodeCNF formula) (answer v formula) t ∧
        (t : ℝ) ≤ (2 : ℝ) ^ (C * (v : ℝ) ^ (1 - η)) *
          (1 + v + (Encoding.encodeCNF formula).length : ℕ) ^ d

noncomputable def satAnswer (v : ℕ) (formula : SAT.CNF (Fin v)) : Bool := by
  classical exact decide (SAT.Satisfiable formula)

def WeakETH : Prop := ¬ PowerSavingDecision satAnswer

end MultitapeWeakETH

end OAI.Computability


