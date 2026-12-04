-- Prove2me | Definitions.hex_17.hex_8c.Def_HypRecov_UniformSketchGuarantee
-- name    : HypRecov_UniformSketchGuarantee
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-04T05:19:09.247478+00:00
-- url     : https://prove2.me/theorems/178c6cee-a8e4-507a-b21d-6827656b22bd
-- title:
--   Guarantee of a one-pass linear sketch whose coin sizes are computed by fixed machines
-- statement:
--   A randomized one-pass linear sketch in the sense of `SketchGuarantee` consists of four machines (initializer, update, subtraction, decoder) and two coin-size functions: the number of coins $N(n,r,k,m)$ and the size of the coin alphabet $M(n,r,k,m)$, where $m=\lceil 1/\eta\rceil$. The coins are uniform on $\{0,\dots,M-1\}^N$.
--
--   A sketch has **uniformly computed coin sizes** (`CoinSizesComputed`) when two fixed machines, given the parameters $n,r,k,m$ in binary, output the binary digits of $N(n,r,k,m)$ and of $M(n,r,k,m)$ respectively, each within the time budget $C\,(w(1+\log_2(1/\eta)))^c$ of the sketch.
--
--   The **uniform sketch guarantee** (`UniformSketchGuarantee`) at order $q$ is the conjunction of the guarantee `SketchGuarantee` (space, time and success probability at least $1-\eta$ on every valid $q$-projection stream fixed before the coins) and of `CoinSizesComputed`.
--
--   **Formalization Note** In `SketchGuarantee` alone the functions $N$ and $M$ are arbitrary. They are then a channel of nonuniform advice: a sketch may take $N=1$ when $n$ lies in an undecidable set and $N=0$ otherwise, and its initializer reads the answer off the length of its coin list. This was observed by Yu-Fang Chen, Kai-Min Chung, Shih-Han Hung and Yi Lee. The paper's algorithm is uniform: the numbers of random bits, random integers and seeds it draws are computed from $n,r,k,\eta$ (for example Appendix C, p. 36: "Sample independent uniform integers in $[P,2P-1]$, accepting the first prime", with $P$ a power of two). When the four machines, the two coin-size machines and the constants $C,c$ are chosen before the parameters, the sketch depends on the parameters only through computation by fixed machines. The uniform guarantee implies `SketchGuarantee` with the same sketch and constants.
-- source:
--   Zhang, Chen, Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 submission (manuscript sha256 719dcfff…), Theorem 1.1, p. 2; Appendix C, p. 36

import Mathlib
import Definitions.hex_64.hex_89.Def_HypRecov_SketchGuarantee

namespace HypRecov

/-- **Two machines that compute the coin sizes of a linear sketch.** Zhang, Chen, Shen, *Hypergraph
Recovery from Anonymous Projection Streams*, STOC 2027 submission (manuscript sha256 719dcfff…),
Theorem 1.1, p.2 (PDF p.3): "Preprocessing, per-fragment update and decoding take time polynomial in
n, r, k, log(1/η)."

`count` computes the number of coins `N` and `alphabet` the alphabet size `M` of a `LinearSketch`
from the parameters `n, r, k` and `m = ⌈1/η⌉₊`. -/
structure CoinSizeMachines where
  count : Turing.TM2ComputableAux Bool Bool
  alphabet : Turing.TM2ComputableAux Bool Bool

/-- **The coin sizes of a sketch are computed by fixed machines within the time budget.**
`CoinSizesComputed A G C c n r k w η` holds when, with `m = ⌈1/η⌉₊`, the machine `G.count` on the
parameters `encParams n r k m` outputs the binary digits of `A.N n r k m`, and `G.alphabet` on the
same input outputs the binary digits of `A.M n r k m`, each within `timeBudget C c w η 0` steps.

**Formalization Note.** In `LinearSketch` the fields `N` and `M` are arbitrary functions of the
parameters. Left unconstrained they are a channel of nonuniform advice: a sketch may take
`N n r k m = 1` when `n` belongs to an undecidable set and `0` otherwise, and its initializer learns
the answer from the length of its coin list (observed by Yu-Fang Chen, Kai-Min Chung, Shih-Han Hung
and Yi Lee). The paper's algorithm is uniform: it draws a number of random bits, random integers of
an interval and seeds that it computes from `n, r, k, η` (Appendix C, p.36, PDF p.37: "Sample independent uniform integers in [P, 2P − 1], accepting the first
prime", with `P` a power of two). This predicate
states that uniformity. Digits are `Nat.bits`, least significant first. -/
def CoinSizesComputed (A : LinearSketch) (G : CoinSizeMachines) (C c n r k w : ℕ) (η : ℝ) : Prop :=
  SpikyCVP.RunsWithin G.count (encParams n r k ⌈1 / η⌉₊) (A.N n r k ⌈1 / η⌉₊).bits
      (timeBudget C c w η 0) ∧
    SpikyCVP.RunsWithin G.alphabet (encParams n r k ⌈1 / η⌉₊) (A.M n r k ⌈1 / η⌉₊).bits
      (timeBudget C c w η 0)

/-- **The guarantee of a uniform one-pass linear sketch at order `q`.** Zhang, Chen, Shen,
*Hypergraph Recovery from Anonymous Projection Streams*, STOC 2027 submission (manuscript sha256
719dcfff…), Theorem 1.1, p.2 (PDF p.3).

`UniformSketchGuarantee A G C c n r k w η q Correct` is `SketchGuarantee A C c n r k w η q Correct`
together with `CoinSizesComputed A G C c n r k w η`: the sketch meets every space, time and
correctness requirement of `SketchGuarantee`, and the number of coins and the size of their alphabet
are the outputs of the two fixed machines `G` on the parameters, within the time budget.

**Formalization Note.** When the machines `A`, `G` and the constants `C, c` are chosen before
`n, r, k, η`, nothing in the sketch depends on the parameters except through computation by a fixed
machine. -/
def UniformSketchGuarantee (A : LinearSketch) (G : CoinSizeMachines) (C c n r k w : ℕ) (η : ℝ)
    (q : ℕ) (Correct : Finset (Finset (Fin n)) → List Bool → Prop) : Prop :=
  SketchGuarantee A C c n r k w η q Correct ∧ CoinSizesComputed A G C c n r k w η

end HypRecov


