-- Prove2me | Definitions.hex_9c.hex_e8.Def_IntMul_ParamMachine
-- name    : IntMul_ParamMachine
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-01T00:01:06.367247+00:00
-- url     : https://prove2.me/theorems/9ce892e0-c67b-570e-a208-70541da992ca
-- title:
--   Parameterized multitape machines with a parameter tape
-- statement:
--   A **parameterized multitape machine** is a deterministic finite-alphabet multitape Turing machine together with a designated *parameter tape*, distinct from the input and output tapes.  Initially the input tape holds $\triangleright\,x\#y\,\square\square\cdots$, the parameter tape holds $\triangleright\,p\,\square\square\cdots$ for a binary parameter word $p$, every other tape holds only the start marker and blanks, and every head is on cell $0$.
--
--   For a machine $M$, a parameter tape index $\tau$, a parameter word $p$, a length $n\ge 1$ and a real budget $T$, the predicate $\operatorname{ParamMultipliesAt}(M,\tau,p,n,T)$ asserts that for every pair of $n$-bit strings $x,y$ the machine, started on $x\#y$ with parameter $p$, halts within $T$ steps with the $2n$-bit binary representation of $\operatorname{val}(x)\operatorname{val}(y)$ on its output tape, followed by blanks.  It is the parameterized analogue of the platform predicate $\operatorname{MultipliesAt}$.
--
--   This interface is used by Section 6 of the November 24, 2026 OpenAI preprint *The logarithmic exponent of integer multiplication on tapes*.  A single fixed interpreter reads a candidate-program description from its parameter tape and runs that program on the two inputs; Section 6.3 then schedules the same interpreter over all parameter words.  Keeping the parameter on a tape, rather than hard-wiring it into the transition table, is what allows one physical machine to serve every fixed exponent.
--
--   **Formalization Note** The Lean definition is `IntMul.ParamMultipliesAt M paramTape p n T`, built from the initial configuration `IntMul.MultitapeTM.initCfgParam` and the halting predicate `IntMul.MultitapeTM.HaltsWithOutputParam`.  The theorems that use it require the parameter tape to be different from the input and output tapes.
-- source:
--   OpenAI, *The logarithmic exponent of integer multiplication on tapes*, November 24, 2026, commit 92b516ef8e2abf66c3db7aa31438d3010bc7956f, Section 6 ('One machine for all exponents'), especially the interpreter paragraph in Section 6.2 ('A fixed interpreter can simulate each candidate with one coded work tape per head and one tape for the transition list') and Section 6.3 ('Scheduling within linear space'), p. 30.  Lean development: lean/OAI/Computability/NearSquareRoot/FixedCandidate.lean and PhysicalKernelProfiles.lean (`uniform_of_profiles`).  https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

/-!
# Parameterized multiplication machines

A parameterized machine is a `MultitapeTM` together with a designated parameter
tape.  The parameter word is written on that tape in the initial configuration,
and correctness and running time are measured exactly as for the unparameterized
`MultipliesAt` predicate.

This is the interface used by Section 6 of the November 24, 2026 OpenAI preprint
*The logarithmic exponent of integer multiplication on tapes*.  A fixed
interpreter reads a candidate-program description from its parameter tape and
runs that program on the two inputs; Section 6.3 then schedules the same
interpreter over every parameter word.  Keeping the parameter on a tape, rather
than encoding it into the transition table, is what lets one physical machine
serve all fixed exponents.
-/

namespace IntMul

namespace MultitapeTM

variable (M : MultitapeTM)

/-- The initial configuration with a parameter word on `paramTape`: the input
tape holds `▷ x # y □ □ …`, the parameter tape holds `▷ p □ □ …`, every other
tape holds `▷ □ □ …`, and every head is on cell `0`. -/
def initCfgParam (paramTape : Fin M.k) (p x y : List Bool) : M.Cfg where
  state := M.qStart
  cells := fun i =>
    if i = M.inTape then M.tapeOf (x.map M.bitSym ++ M.sep :: y.map M.bitSym)
    else if i = paramTape then M.tapeOf (p.map M.bitSym)
    else M.tapeOf []
  head := fun _ => 0

/-- On input `x#y` with parameter `p` on `paramTape`, after `t` steps the
machine is in state `HALT` and the output tape holds exactly `▷ w □ □ …`. -/
def HaltsWithOutputParam (paramTape : Fin M.k) (p x y : List Bool) (t : ℕ)
    (w : List Bool) : Prop :=
  (M.step^[t] (M.initCfgParam paramTape p x y)).state = M.qHalt ∧
    (M.step^[t] (M.initCfgParam paramTape p x y)).cells M.outTape =
      M.tapeOf (w.map M.bitSym)

end MultitapeTM

/-- `M` with parameter `p` on `paramTape` multiplies `n`-bit integers within
`T` steps: for all `x, y ∈ {0,1}ⁿ`, on input `x#y` and parameter `p` the
machine halts with output `bin_{2n}(val x · val y)` using at most `T` steps. -/
def ParamMultipliesAt (M : MultitapeTM) (paramTape : Fin M.k) (p : List Bool)
    (n : ℕ) (T : ℝ) : Prop :=
  ∀ x y : List Bool, x.length = n → y.length = n →
    ∃ t : ℕ, (t : ℝ) ≤ T ∧
      M.HaltsWithOutputParam paramTape p x y t (bin (2 * n) (val x * val y))

end IntMul


