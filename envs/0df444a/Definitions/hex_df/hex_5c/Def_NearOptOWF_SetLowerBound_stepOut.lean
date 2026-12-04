-- Prove2me | Definitions.hex_df.hex_5c.Def_NearOptOWF_SetLowerBound_stepOut
-- name    : NearOptOWF_SetLowerBound_stepOut
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T11:52:06.36889+00:00
-- url     : https://prove2.me/theorems/df5c2dd3-63c6-5ffc-95e3-8ea35b981504
-- title:
--   Goldwasser–Sipser set lower-bound verifier: parameters, acceptance predicate and step output
-- statement:
--   The verifier of the set lower-bound protocol for nmCAPP (Ilango–Lombardi–Tu, Theorem 3.2, citing Goldwasser–Sipser), on an instance $I = (n, w, C, \beta, k)$.
--
--   - `copies I` is $t = 4k$, `hashLen I` is $\ell = \mathrm{size}(\beta^t) + 2$ (binary length plus two), `dim I` is $tn$ and `numCoins I` is $\ell\,(tn+1)$.
--   - `block I m j` is the $j$-th length-$(n+w)$ block $(x_j,u_j)$ of the message $m$, and `xvec I m` is the concatenation $x_0\cdots x_{t-1}$ of the first $n$ bits of the blocks.
--   - `row I coins r` is the $r$-th run of $tn+1$ coins, and `hashBit row v` is $\mathrm{row}_{|v|} + \sum_{i<|v|} \mathrm{row}_i v_i$ over $\mathrm{GF}(2)$.
--   - `accept I coins m` holds when $|m| = t(n+w)$, the circuit $C$ outputs $1$ on every block, and all $\ell$ hash bits of `xvec I m` are $0$.
--   - `stepOut I coins pms` is the tuple $([0], \mathrm{coins})$ when there is no prover message, and $([1], [\mathrm{accept}])$ for the first prover message otherwise.
-- source:
--   Ilango, Lombardi, Tu, Near-Optimal One-Way Functions, Direct Product Hardness and Hash Functions from iO and NP versus coNP, STOC 2027 submission (https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1276.pdf), p. 8, Theorem 3.2, the set lower-bound protocol.

import Mathlib
import Definitions.hex_5f.hex_d4.Def_NearOptOWF_NmCAPPInst
import Definitions.hex_3b.hex_d4.Def_KarpLiptonOM_Circuit_eval
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup

namespace NearOptOWF.SetLowerBound

/-- The number of independent copies of the set used by the protocol. -/
def copies (I : NmCAPPInst) : ℕ := 4 * I.k

/-- The number of output bits of the hash function. -/
def hashLen (I : NmCAPPInst) : ℕ := Nat.size (I.β ^ copies I) + 2

/-- The number of input bits of the hash function: one `x`-block per copy. -/
def dim (I : NmCAPPInst) : ℕ := copies I * I.n

/-- The number of verifier coins: one row of `dim + 1` bits per hash output bit. -/
def numCoins (I : NmCAPPInst) : ℕ := hashLen I * (dim I + 1)

/-- The `j`-th block `(x_j, u_j)` of the prover's message. -/
def block (I : NmCAPPInst) (m : List Bool) (j : ℕ) : List Bool :=
  (m.drop (j * (I.n + I.w))).take (I.n + I.w)

/-- The concatenation `x_0 x_1 …` of the `x`-parts of the blocks. -/
def xvec (I : NmCAPPInst) (m : List Bool) : List Bool :=
  (List.range (copies I)).flatMap fun j => (block I m j).take I.n

/-- The `r`-th row of the coin string: `dim` coefficients followed by the constant term. -/
def row (I : NmCAPPInst) (coins : List Bool) (r : ℕ) : List Bool :=
  (coins.drop (r * (dim I + 1))).take (dim I + 1)

/-- The affine functional over `GF(2)` given by `row`, evaluated at `v`:
`row_d + Σ_{i < d} row_i · v_i`, with `d` the length of `v`. -/
def hashBit (row v : List Bool) : Bool :=
  (List.zipWith (· && ·) row v).foldl xor (row.getD v.length false)

/-- The verifier's decision: the message has one block per copy, the circuit accepts every block,
and the hash of the concatenated `x`-parts is zero. -/
def accept (I : NmCAPPInst) (coins m : List Bool) : Bool :=
  decide (m.length = copies I * (I.n + I.w)) &&
    ((List.range (copies I)).all fun j => I.C.eval (block I m j)) &&
    ((List.range (hashLen I)).all fun r => !hashBit (row I coins r) (xvec I m))

/-- The output of one verifier step: with no prover message yet, the verifier sends all its coins;
after the prover message it outputs its decision. -/
def stepOut (I : NmCAPPInst) (coins : List Bool) (pms : List (List Bool)) : List Bool :=
  if pms = [] then QAdvFew.PoQOracle.tup [[false], coins]
  else QAdvFew.PoQOracle.tup [[true], [accept I coins (pms.headD [])]]

end NearOptOWF.SetLowerBound


