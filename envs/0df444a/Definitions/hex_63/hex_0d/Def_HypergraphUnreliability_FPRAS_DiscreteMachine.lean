-- Prove2me | Definitions.hex_63.hex_0d.Def_HypergraphUnreliability_FPRAS_DiscreteMachine
-- name    : HypergraphUnreliability_FPRAS_DiscreteMachine
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:58:35.45746+00:00
-- url     : https://prove2.me/theorems/630dbdd8-cb45-4697-9379-b1e0c0b128b9
-- title:
--   The deterministic phases of the discrete sampler
-- statement:
--   The functions computed by the deterministic phases of a fair-bit machine that runs the discrete protected-pair sampler (definition `HypergraphUnreliability_FPRAS_DiscreteSampler`).
--
--   1. For a rational $q$, $\mathrm{outFrac}(q)$ is the written fraction with numerator $\max(\mathrm{num}(q),0)$ and the reduced denominator of $q$. For $q\ge0$ its value is $q$.
--   2. For a bit word $w$, the **bit budget** $B(w)$ is the sampler's total number of random bits on $x$ if $w$ is the encoding of an input $x$, and $0$ otherwise.
--   3. The **deterministic phase** $F$ takes the bridge input made of the encoding of an input $x$ and a list of exactly $B(x)$ coins. It returns the code of the fraction $\mathrm{outFrac}(\hat u)$, where $\hat u$ is the sampler's output on the bit stream given by the coins, with positions beyond the list reading $0$. On every other word it returns the empty word.
--
--   A fair-bit machine computes $B$ from its input, draws $B$ fair bits, and then computes $F$.
--
--   **Formalization Note.** The parsed input and coins are obtained by choice. They are unique because the encoding is injective and the bridge input is self-delimiting.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Theorem 1.1 (p. 2): the implementation of the discrete sampler HypergraphUnreliability_FPRAS_DiscreteSampler on the fair-bit machine model.

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler
import Definitions.hex_4a.hex_23.Def_HypergraphUnreliability_FPRAS_CoinBridge

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

namespace Discrete

/-- A nonnegative rational written as a fraction: numerator `max(num, 0)` and the (positive)
reduced denominator. -/
def outFrac (q : ℚ) : Frac := ⟨q.num.toNat, q.den⟩

/-- The bit budget read from a word: `totalBits x` if the word is the encoding of an instance `x`,
and `0` otherwise. -/
def bridgeBudget (w : List Bool) : ℕ :=
  if h : ∃ x : RawInstance, x.encode = w then totalBits (Classical.choose h) else 0

/-- The deterministic phase of the sampler: on the word `bridgeInput x.encode coins` with
`coins` of length `totalBits x`, the code of the output of the discrete sampler on the bit stream
`coins` (positions beyond the list read `false`); on any other word, the empty word. -/
def machineF (v : List Bool) : List Bool :=
  if h : ∃ (x : RawInstance) (coins : List Bool),
      coins.length = totalBits x ∧ v = bridgeInput x.encode coins then
    fracCode (outFrac (output (Classical.choose h)
      (fun i => (Classical.choose (Classical.choose_spec h)).getD i false)))
  else []

end Discrete

end HypergraphUnreliability.FPRAS


