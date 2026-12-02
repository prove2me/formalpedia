-- Prove2me | Definitions.hex_d9.hex_75.Def_OAIIntMulBelowNLogN
-- name    : OAIIntMulBelowNLogN
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T16:24:00.316155+00:00
-- url     : https://prove2.me/theorems/d9755f74-46b3-5320-b245-5a221a24dddc
-- title:
--   The proposition that one fixed multitape machine multiplies n-bit integers in time O(n (lg n)^{1-2^{-182}}) (OpenAI's integer-multiplication-below-n-log-n goal)
-- statement:
--   One definition, `OAI.Computability.IntegerMultiplication.Goal : Prop`, in the tape model of `Def_OAIIntMulTapeModel`.
--
--   `Goal` says: there are types $A$ (alphabet), $Q$ (states) and $I$ (tape indices), all finite, an injective encoding $\mathrm{bit} : \{0,1\} \to A$, symbols $\mathrm{sep}$ and $\mathrm{blank}$ with $\mathrm{sep} \ne \mathrm{blank}$ and no bit symbol equal to either, an input tape $\mathrm{inp}$, an output tape $\mathrm{out}$, a start state, one machine $m$ and one natural number $C$, such that for every $n \ge 1$ and all bit lists $x, y$ of length $n$ the following holds. Start in the start state with the input tape loaded with $\mathrm{bit}(x)\,\mathrm{sep}\,\mathrm{bit}(y)$ and every other tape blank, each head at cell $0$. Then for some $t$ the machine runs exactly $t$ steps to a configuration where it halts, the output tape then holds exactly $\mathrm{bit}(z)$ (and blanks elsewhere) for a bit list $z$ of length $2n$ with $\mathrm{bitValue}(z) = \mathrm{bitValue}(x)\cdot\mathrm{bitValue}(y)$, and
--   $$t \;\le\; C\, n\, \bigl(\max(1, \lceil \log_2 n\rceil)\bigr)^{\,1 - 2^{-182}}.$$
--   The machine is deterministic, so $t$ is its running time on $(x, y)$ and the bound is a worst-case bound over all inputs of length $n$. $\mathrm{bitValue}$ reads the first bit as most significant, so $z$ is the binary representation of the product padded on the left to length $2n$.
--
--   Source: OpenAI's openai/math, result family 109, comparator challenge `lean/ComparatorChallenges/NearSquareRootMultiplication.lean` at commit 3344da5 (Apache License 2.0), the definition `Goal`, copied unchanged apart from the import, narrowed from all of Mathlib to `Mathlib.Analysis.SpecialFunctions.Pow.Real` and the tape-model bundle (the definition elaborates to the same term). It encodes Theorem 1 of OpenAI, [Integer multiplication below n log n](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf) (September 23, 2026), p. 3, whose "lg n = max{⌈log₂ n⌉, 1}" is the $\max(1, \lceil\log_2 n\rceil)$ above.
-- source:
--   OpenAI, "Integer multiplication below n log n" (preprint, September 23, 2026), Theorem 1, p. 3, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf; OpenAI Math Release, result family 109; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NearSquareRootMultiplication.lean, Apache License 2.0

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel

namespace OAI
namespace Computability

namespace IntegerMultiplication

def Goal : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I)
    (start : Q) (m : TM.Rule A Q I)
    (C : ℕ),
    Function.Injective bit ∧ (∀ b, bit b ≠ blank ∧ bit b ≠ sep) ∧ sep ≠ blank ∧
    ∀ (n : ℕ), 0 < n → ∀ (x y : List Bool), x.length = n → y.length = n →
      ∃ (finish : TM.Config A Q I) (t : ℕ) (z : List Bool),
        (∃ initTape : I → TM.Tape A,
          initTape inp = TM.Tape.loaded blank (x.map bit ++ [sep] ++ y.map bit) ∧
          (∀ i, i ≠ inp → initTape i = TM.Tape.loaded blank []) ∧
          Trace (TM.advance m) { pc := start, tape := initTape } t finish) ∧
        TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧
        z.length = 2*n ∧ bitValue z = bitValue x * bitValue y ∧
        (t : ℝ) ≤ C * (n : ℝ) *
          ((max 1 (Nat.clog 2 n) : ℕ) : ℝ) ^ ((1 : ℝ) - (2 : ℝ)⁻¹ ^ (182 : ℕ))

end IntegerMultiplication

end Computability
end OAI


