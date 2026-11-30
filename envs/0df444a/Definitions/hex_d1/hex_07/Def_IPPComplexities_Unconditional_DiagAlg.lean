-- Prove2me | Definitions.hex_d1.hex_07.Def_IPPComplexities_Unconditional_DiagAlg
-- name    : IPPComplexities_Unconditional_DiagAlg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:28:47.325558+00:00
-- url     : https://prove2.me/theorems/d107e8a1-feb9-53f7-84a8-f0f2d4ba4da2
-- title:
--   The diagonal property $\Pi$ of Theorem 1.1 and its parameters
-- statement:
--   This file defines the explicit diagonal property used for Theorem 1.1, together with all numerical parameters of the diagonalization.
--
--   For a length $n$ let $d=\lfloor n/16\rfloor$, $D=2^{d+1}$ (the number of heap slots of a code tree and the size of a prover table), $k=256(n+D+1)$ (the number of sampled trees), $w=n+3$ (the bit width of a node label) and $\ell=k\,D\,w$ (the length of a code). A code is a natural number $r<2^{\ell}$; the label of node $\mathrm{pos}$ of tree $j$ is the $w$-bit digit
--   $$\mathrm{label}(r,j,\mathrm{pos})=\Big\lfloor r/2^{w(jD+\mathrm{pos})}\Big\rfloor \bmod 2^{w}.$$
--
--   A label $l$ has type $l \bmod 8$ and argument $\lfloor l/8\rfloor$. Running a tree on an input index $x$ against a prover table $P$ starts at heap position $1$ with transcript index $1$ and performs at most $d+1$ steps: type $0$/$1$ halts rejecting/accepting; type $2$ moves to child $2\mathrm{pos}+x_i$ where $x_i$ is bit $i=\lfloor l/8\rfloor$ of $x$; types $3$/$4$ send the bit $0$/$1$ (moving to child $2\mathrm{pos}+b$ and transcript index $2\tau+b$); type $5$ receives the bit $b=P_\tau$ from the table; every other type, and running out of steps, rejects.
--
--   The distinguisher $D_r$ of a code accepts an input index $x<2^n$ if some table $P<2^{D}$ makes at least half of the $k$ trees accept. A mask $S<2^{2^n}$ (a set of input indices, via its binary digits) is *good* if no code $r<2^\ell$ satisfies both $|D_r|\le 2^{\lfloor n/4\rfloor+\lfloor n/2\rfloor}$ and $S\subseteq D_r$. The search takes the first mask with exactly $2^{\lfloor n/4\rfloor}$ elements that is good, and the property is
--   $$\Pi=\{w\in\{0,1\}^*:\ \text{the search at length }|w|\text{ succeeds with mask }S\text{ and } \mathrm{idx}(w)\in S\},$$
--   where $\mathrm{idx}(w)=\sum_i w_i2^i$ is the little-endian index of $w$.
--
--   This is the property $\Pi$ of the proof of Theorem 1.1: a set of size $2^{n/4}$ that fools every verifier strategy admitting a short description; here the descriptions are lists of sampled deterministic plans in a fixed full-tree format, and the decision procedure is a brute-force search running in double-exponential time.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (printed pp. 8–9) and Lemma 3.1 (p. 7)

import Definitions.hex_70.hex_4e.Def_IPPComplexities_Unconditional_validity
import Definitions.hex_37.hex_1d.Def_IPPComplexities_Unconditional_timedDecider

namespace IPPComplexities.Unconditional.Diag

/-- Bit `i` of the natural number `a`, as `0` or `1`. -/
def bit (a i : ℕ) : ℕ := a / 2 ^ i % 2

/-- Plan depth handled by the diagonalization at length `n`. -/
def dep (n : ℕ) : ℕ := n / 16

/-- Number of heap slots of a code tree (positions `0, …, slots n - 1`; position `0` unused),
equal to the size of a prover table. -/
def slots (n : ℕ) : ℕ := 2 ^ (dep n + 1)

/-- Number of sampled code trees. -/
def samples (n : ℕ) : ℕ := 256 * (n + slots n + 1)

/-- Bit width of a node label. -/
def width (n : ℕ) : ℕ := n + 3

/-- Bit length of a code. -/
def codeLen (n : ℕ) : ℕ := samples n * slots n * width n

/-- Size of the diagonal set at length `n`. -/
def setSize (n : ℕ) : ℕ := 2 ^ (n / 4)

/-- Size cap for candidate distinguishers. -/
def capSize (n : ℕ) : ℕ := 2 ^ (n / 4 + n / 2)

/-- Label of node `pos` of tree `j` inside the code `r`. -/
def label (n r j pos : ℕ) : ℕ := r / 2 ^ (width n * (j * slots n + pos)) % 2 ^ width n

/-- Run of one deterministic code tree, given by its label function, on the input with index `x`
against the pure prover table `P`.  Label `l` has type `l % 8` and argument `l / 8`:
0/1 halt (reject/accept), 2 query input bit `l / 8`, 3/4 send bit 0/1, 5 receive a prover bit,
other types reject.  `pos` is the heap position, `τ` the heap index of the transcript. -/
def runWith (lab : ℕ → ℕ) (x P : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pos, τ =>
    if lab pos % 8 = 0 then false
    else if lab pos % 8 = 1 then true
    else if lab pos % 8 = 2 then runWith lab x P f (2 * pos + bit x (lab pos / 8)) τ
    else if lab pos % 8 = 3 then runWith lab x P f (2 * pos) (2 * τ)
    else if lab pos % 8 = 4 then runWith lab x P f (2 * pos + 1) (2 * τ + 1)
    else if lab pos % 8 = 5 then runWith lab x P f (2 * pos + bit P τ) (2 * τ + bit P τ)
    else false

/-- Run of tree `j` of code `r`. -/
def runCode (n r j x P : ℕ) : Bool := runWith (label n r j) x P (dep n + 1) 1 1

/-- Number of accepting trees of code `r` on input index `x` against prover table `P`. -/
def acceptCount (n r x P : ℕ) : ℕ :=
  ((Finset.range (samples n)).filter (fun j => runCode n r j x P = true)).card

/-- The distinguisher of code `r`: some prover table makes at least half of the trees accept. -/
def inD (n r x : ℕ) : Prop := ∃ P < 2 ^ slots n, samples n ≤ 2 * acceptCount n r x P

open Classical in
/-- Number of input indices accepted by the distinguisher of code `r`. -/
noncomputable def dCard (n r : ℕ) : ℕ := ((Finset.range (2 ^ n)).filter (fun x => inD n r x)).card

/-- `S` (a bit mask over input indices) is not separated by any small distinguisher. -/
def Good (n S : ℕ) : Prop :=
  ∀ r < 2 ^ codeLen n, ¬ (dCard n r ≤ capSize n ∧ ∀ x < 2 ^ n, bit S x = 1 → inD n r x)

/-- Number of input indices in the mask `S`. -/
def popcount (n S : ℕ) : ℕ := ((Finset.range (2 ^ n)).filter (fun x => bit S x = 1)).card

/-- The search predicate. -/
def Test (n S : ℕ) : Prop := popcount n S = setSize n ∧ Good n S

/-- Little-endian index of a bit string: the first bit is the least significant. -/
def idx : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * idx w

open Classical in
/-- First mask passing the test, if any. -/
noncomputable def search (n : ℕ) : Option ℕ :=
  (List.range (2 ^ 2 ^ n)).find? (fun S => decide (Test n S))

open Classical in
/-- The decision procedure. -/
noncomputable def alg (w : List Bool) : Bool :=
  match search w.length with
  | some S => decide (bit S (idx w) = 1)
  | none => false

/-- The hard property. -/
def LH : Property := {w | alg w = true}

end IPPComplexities.Unconditional.Diag


