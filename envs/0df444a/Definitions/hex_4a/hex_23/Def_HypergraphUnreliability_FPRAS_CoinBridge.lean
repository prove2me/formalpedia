-- Prove2me | Definitions.hex_4a.hex_23.Def_HypergraphUnreliability_FPRAS_CoinBridge
-- name    : HypergraphUnreliability_FPRAS_CoinBridge
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:57:21.431559+00:00
-- url     : https://prove2.me/theorems/4a238cf2-231f-435b-b441-22ae2b1df8f6
-- title:
--   Codes used to hand random bits to a deterministic machine
-- statement:
--   Three bit codes used when a fair-bit machine is assembled from deterministic machines.
--
--   1. For a natural number $b$ with binary digits $d_{k-1}\cdots d_0$ (most significant first, no leading zeros), its **count code** is $1\,d_{k-1}\,1\,d_{k-2}\cdots1\,d_0\,0$: every digit is preceded by a $1$, and a final $0$ ends the code.
--   2. For a bit word $w=w_1\cdots w_\ell$, its **doubled code** is $1\,w_1\,1\,w_2\cdots1\,w_\ell$. Followed by a $0$ it is self-delimiting.
--   3. For a word $w$ and a list of coins $c_1\cdots c_B$, the **bridge input** is the doubled code of $w$, then $0$, then the coins in reverse order $c_B\cdots c_1$.
--
--   A fair-bit machine first computes the count code of the number $B$ of random bits it needs, then pops $B$ bits from its random tape, and hands the bridge input to a deterministic machine. The coins appear reversed because the machine stacks them one at a time.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Theorem 1.1 (p. 2): the implementation of the discrete sampler HypergraphUnreliability_FPRAS_DiscreteSampler on the fair-bit machine model.

import Mathlib
import Definitions.hex_54.hex_a8.Def_HypergraphUnreliability_FPRAS_Machine

noncomputable section

namespace HypergraphUnreliability.FPRAS

/-- Self-delimiting code of a natural number `b` used by the coin bridge: its binary digits from
the most significant one down, each written as the pair `true, digit`, followed by `false`. -/
def bridgeCountCode (b : ℕ) : List Bool :=
  ((Nat.bits b).reverse.flatMap fun c => [true, c]) ++ [false]

/-- The doubled code of a bit word: every bit `c` written as the pair `true, c`. Followed by a
single `false` it is self-delimiting. -/
def doubledCode (w : List Bool) : List Bool := w.flatMap fun c => [true, c]

/-- The input handed to the deterministic phase of the coin bridge: the doubled input word, a
separator, and the `B` random bits read from the tape, last bit first. -/
def bridgeInput (w : List Bool) (coins : List Bool) : List Bool :=
  doubledCode w ++ false :: coins.reverse

end HypergraphUnreliability.FPRAS


