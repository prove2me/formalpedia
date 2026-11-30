-- Prove2me | Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
-- name    : RecGaussColoring_T15_Alg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:00:08.379321+00:00
-- url     : https://prove2.me/theorems/267e0d5b-b3ab-5267-8808-f34af4faf28e
-- title:
--   Explicit randomized independent-set algorithm of Theorem 1.5 (SDP ellipsoid, Gaussian sampler, KMS rounding)
-- statement:
--   An explicit, exact-rational specification of the randomized independent-set algorithm behind Theorem 1.5 of Narang–Tang (vector coloring, Gaussian threshold rounding, Karger–Motwani–Sudan matching step, amplification). The input is an encoded graph $[n, a_{00}, a_{01}, \dots, a_{n-1,n-1}]$ (row-major adjacency, the format of `encGraph`) and a coin sequence.
--
--   1. **Vector coloring.** The free coordinates are the upper-triangle pairs $y = (y_{ij})_{i<j}$. The matrix $G(y)$ has unit diagonal, entry $-\tfrac12$ on edges and $y_{ij}$ on non-edges. With $\eta = 1/(n+1)^2$, a central-cut ellipsoid method (rounded cuts `cutUpdate` and the exact rational positive-semidefiniteness test `psdWitness` of the published `STOC2027BoolCSP_Approximation_SDPSolver`) searches, from the ball of squared radius $4m+4$ ($m = \binom n2$), for a center with $G(y) + \eta I \succeq 0$. The iteration count is $T = (2m+2)\, m\,(\lfloor \log_2 \lceil R_0^2/r^2 \rceil \rfloor + 1)$ with $r = \eta/2$, and the precision is $2T + 16 + 5m$ bits. The output is $W = (G(y) + \eta I)/(1+\eta)$.
--
--   2. **Gaussian rounding.** $W = L D L^{\mathsf T}$ is computed exactly by symmetric pivoting. The factor $M_{ik} = L_{ik}\sqrt{D_k}$ is approximated with integer square roots. Approximate standard Gaussians $\tilde\xi_k$ are produced by the sampler of Lemma 7.3 (`Sampler.sampleOut`) from disjoint blocks of $b = 12\,\mathrm{size}(n) + 12$ coin bits. The selected set is $\{ i : \tilde t \le (\tilde M \tilde\xi)_i \}$.
--
--   3. **Threshold.** For rational $c = p/q$, $\tilde t$ is the lower end of a bisection on $[0, \mathrm{size}(n) + 2]$. The bisection test is $n^{q}\, \tilde\Phi(x)^{5q+3p} \ge 1$, where $\tilde\Phi(x) = (1 - S_L(x)/S_L(T))/2$ and $S_L$ is the truncated Taylor series of $\int_0^x e^{-u^2/2}\,du$. So $\tilde t$ approximates the root of $\bar\Phi(t) = n^{-1/(5+3c)}$.
--
--   4. **KMS step.** A greedy maximal matching of the selected set (scanning the pairs $i<j$ in lexicographic order) is computed, and the matched vertices are removed.
--
--   5. **Amplification.** The algorithm runs $n^2$ trials on disjoint coin blocks and returns the largest output set as a characteristic vector of length $n$.
--
--   This specification is shared by the correctness statements (vector coloring, threshold, one trial, the whole algorithm) and by the statement that one integer-RAM program implements it in polynomial time. Every child lemma of the decomposition of Theorem 1.5 refers to it.
-- source:
--   Narang–Tang, Improved SDP Coloring of 3-Colorable Graphs (STOC 2027 #295), Theorem 1.5 (p. 5) and §3.2 (p. 21); ellipsoid and sampler pieces from STOC2027BoolCSP §7.1 and Lemma 7.3.

import Definitions.hex_5f.hex_b8.Def_RecGaussColoring_Main_Progress
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler

/-!
# The randomized independent-set algorithm of Theorem 1.5 (Narang–Tang), made explicit

A concrete, exact-rational specification of the algorithm behind Theorem 1.5:

1. **Vector coloring by a feasibility ellipsoid method.** The free coordinates are the
   upper-triangle pairs `y : Pair n → ℚ`; `gram adj y` has unit diagonal, `-1/2` on edges and `y`
   elsewhere. Starting from the ball of squared radius `4m + 4` (`m` = number of pairs), each
   iteration tests `gram adj c + η I ⪰ 0` (`η = 1/(n+1)²`) at the center `c` with the exact pivoting
   test `psdWitness`; on success the center is recorded, otherwise the rounded central cut
   `cutUpdate` (both from the published `STOC2027BoolCSP_Approximation_SDPSolver`) is applied with
   the cut direction `cutVec`. The output is `W = (gram adj y + η I)/(1 + η)`.
2. **Gaussian rounding.** `W = L D Lᵀ` exactly (`ldl`), `M̃_{ik} ≈ L_{ik} √D_k` (`factorApprox`,
   integer square roots), `ξ̃_k` = the Lemma 7.3 sampler `Sampler.sampleOut` on disjoint blocks of
   `b` coin bits, `Z̃ = M̃ ξ̃`; the selected set is `{i | t ≤ Z̃_i}`.
3. **Threshold.** For a rational `c`, `thresh c n` is a certified bisection for the root of
   `PhiTail t = n^{-1/(5+3c)}`, with `Φ` evaluated by truncated Taylor series.
4. **KMS step.** A greedy maximal matching of the selected set is removed (`kmsRound`).
5. **Amplification.** `n²` independent trials; the largest output set is returned as a
   characteristic vector (`algCore`, `alg`).
-/

namespace RecGaussColoring.Main.T15

open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.SDPSolver

/-! ## Graph data -/

/-- Symmetrised, loop-free adjacency. -/
def edge {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n) : Bool :=
  decide (i ≠ j) && (adj i j || adj j i)

/-- The adjacency read from a row-major list preceded by `n` (the format of `encGraph`). -/
def adjOf (l : List ℤ) (n : ℕ) : Fin n → Fin n → Bool :=
  fun i j => decide (l.getD (1 + i.val * n + j.val) 0 ≠ 0)

/-! ## The vector-coloring step -/

/-- Free coordinates of the vector-coloring relaxation: upper-triangle pairs. -/
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The shift `η = 1/(n+1)²`. -/
def eta (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1) ^ 2

/-- The symmetric matrix with unit diagonal, `-1/2` on edges and free coordinates elsewhere. -/
def gram {n : ℕ} (adj : Fin n → Fin n → Bool) (y : Pair n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j =>
    if i = j then 1
    else if edge adj i j then -1 / 2
    else if h : i < j then y ⟨(i, j), h⟩
    else if h' : j < i then y ⟨(j, i), h'⟩
    else 0

/-- The shifted matrix `gram adj y + η I` tested for positive semidefiniteness. -/
def shifted {n : ℕ} (adj : Fin n → Fin n → Bool) (y : Pair n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  gram adj y + eta n • (1 : Matrix (Fin n) (Fin n) ℚ)

/-- The cut direction of a vector `x`: `a_p = ∂/∂y_p (xᵀ gram adj y x)`, i.e. `2 x_i x_j` on a
non-edge pair `p = (i, j)` and `0` on an edge pair. -/
def cutVec {n : ℕ} (adj : Fin n → Fin n → Bool) (x : Fin n → ℚ) : Pair n → ℚ :=
  fun p => if edge adj p.1.1 p.1.2 then 0 else 2 * x p.1.1 * x p.1.2

/-- Number `m` of free coordinates. -/
def dimP (n : ℕ) : ℕ := Fintype.card (Pair n)

/-- Squared initial radius `R₀² = 4m + 4`. -/
def initRadSq (n : ℕ) : ℚ := 4 * (dimP n : ℚ) + 4

/-- Radius `r = η/2` of the ball of feasible points guaranteed around a coloring Gram matrix. -/
def ballRad (n : ℕ) : ℚ := eta n / 2

/-- Volume ratio `R₀² / r²`. -/
def volRatio (n : ℕ) : ℚ := initRadSq n / ballRad n ^ 2

/-- Number of halvings of the determinant: `m (⌊log₂ ⌈R₀²/r²⌉⌋ + 1)`. -/
def halvings (n : ℕ) : ℕ := dimP n * (Nat.log 2 ⌈volRatio n⌉₊ + 1)

/-- Iteration count `T = (2m + 2) · halvings`. -/
def iters (n : ℕ) : ℕ := (2 * dimP n + 2) * halvings n

/-- Working precision `2T + 16 + 5m` (fractional bits). -/
def prec (n : ℕ) : ℕ := 2 * iters n + 16 + 5 * dimP n

/-- Ellipsoid state: center, shape matrix, and the feasible center found so far (if any). -/
structure EState (n : ℕ) where
  c : Pair n → ℚ
  Q : Matrix (Pair n) (Pair n) ℚ
  found : Option (Pair n → ℚ)

/-- Initial state: center `0`, shape `R₀² I`, nothing found. -/
def initE (n : ℕ) : EState n :=
  ⟨0, initRadSq n • (1 : Matrix (Pair n) (Pair n) ℚ), none⟩

/-- One feasibility iteration: once a feasible center is found nothing changes; otherwise test
`gram adj c + η I ⪰ 0` and either record `c` or cut with the separating vector. -/
def sdpStep {n : ℕ} (adj : Fin n → Fin n → Bool) (p : ℕ) (st : EState n) : EState n :=
  match st.found with
  | some _ => st
  | none =>
    match psdWitness n (shifted adj st.c) with
    | none => { st with found := some st.c }
    | some x =>
      let r := cutUpdate p st.c st.Q (cutVec adj x)
      ⟨r.1, r.2, none⟩

/-- The coordinates produced by the ellipsoid method (`0` if no feasible center was found). -/
def sdpCoords (n : ℕ) (adj : Fin n → Fin n → Bool) : Pair n → ℚ :=
  (((sdpStep adj (prec n))^[iters n] (initE n)).found).getD 0

/-- The rational vector-coloring matrix `W = (gram adj y + η I)/(1 + η)`. -/
def sdpOut (n : ℕ) (adj : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℚ :=
  (1 / (1 + eta n)) • shifted adj (sdpCoords n adj)

/-! ## Factorization and Gaussian sampling -/

/-- Exact `L D Lᵀ` factorization by symmetric pivoting on the first diagonal entry. A positive
pivot is eliminated (Schur complement); a nonpositive pivot gets `D = 0` and a zero column. For
a positive semidefinite symmetric `A` this gives `A = L D Lᵀ` with `D ≥ 0`. -/
def ldl : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Matrix (Fin m) (Fin m) ℚ × (Fin m → ℚ)
  | 0, _ => (0, 0)
  | m + 1, A =>
    if 0 < A 0 0 then
      let r := ldl m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)
      ((Fin.cons (Fin.cons 1 0 : Fin (m + 1) → ℚ)
          (fun i => (Fin.cons (A i.succ 0 / A 0 0) (r.1 i) : Fin (m + 1) → ℚ)) :
          Fin (m + 1) → Fin (m + 1) → ℚ),
        (Fin.cons (A 0 0) r.2 : Fin (m + 1) → ℚ))
    else
      let r := ldl m (fun i j => A i.succ j.succ)
      ((Fin.cons (Fin.cons 1 0 : Fin (m + 1) → ℚ)
          (fun i => (Fin.cons 0 (r.1 i) : Fin (m + 1) → ℚ)) :
          Fin (m + 1) → Fin (m + 1) → ℚ),
        (Fin.cons 0 r.2 : Fin (m + 1) → ℚ))

/-- Rational approximation of the factor `M_{ik} = L_{ik} √D_k`:
`sign(L_{ik}) · sqrtLow b (L_{ik}² D_k)`. -/
def factorApprox {n : ℕ} (b : ℕ) (LD : Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ)) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i k => (if LD.1 i k < 0 then -1 else 1) * sqrtLow b (LD.1 i k ^ 2 * LD.2 k)

/-- The approximate factor of `W` used by every trial. -/
def factor (n : ℕ) (W : Matrix (Fin n) (Fin n) ℚ) (b : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  factorApprox b (ldl n W)

/-- Bits per Gaussian sample: `b = 12 (size n) + 12`. -/
def sampBits (n : ℕ) : ℕ := 12 * Nat.size n + 12

/-- `n` approximate standard Gaussians: sample `k` is the Lemma 7.3 sampler applied to the coin
bits `off + k b, …, off + k b + b - 1`. -/
def gaussVec (n b : ℕ) (coins : ℕ → Bool) (off : ℕ) : Fin n → ℚ :=
  fun k => Sampler.sampleOut b (fun j : Fin b => coins (off + k.val * b + j.val))

/-! ## The KMS rounding step -/

/-- All ordered pairs `(i, j)` in lexicographic order. -/
def pairsList (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)

/-- Whether vertex `i` is an endpoint of an edge of the list `M`. -/
def isMatched {n : ℕ} (M : List (Fin n × Fin n)) (i : Fin n) : Bool :=
  M.any fun e => decide (e.1 = i) || decide (e.2 = i)

/-- Greedy maximal matching of the subgraph induced by `sel`: scan the pairs `i < j` in
lexicographic order and take an edge whenever both endpoints are selected and unmatched. -/
def greedyMatching {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) :
    List (Fin n × Fin n) :=
  (pairsList n).foldl
    (fun M e =>
      if decide (e.1 < e.2) && sel e.1 && sel e.2 && edge adj e.1 e.2 &&
          !isMatched M e.1 && !isMatched M e.2 then M ++ [e] else M) []

/-- KMS output: the selected vertices not covered by the greedy maximal matching. -/
def kmsRound {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) : Fin n → Bool :=
  fun i => sel i && !isMatched (greedyMatching adj sel) i

/-- One trial with factor `Mt`, threshold `t`, `b`-bit samples read from the coins at offset
`off`: select `{i | t ≤ (Mt ξ̃)_i}` and apply the KMS step. -/
def trialSet {n : ℕ} (adj : Fin n → Fin n → Bool) (Mt : Matrix (Fin n) (Fin n) ℚ) (t : ℚ)
    (b : ℕ) (coins : ℕ → Bool) (off : ℕ) : Fin n → Bool :=
  let ξ := gaussVec n b coins off
  kmsRound adj (fun i => decide (t ≤ ∑ k, Mt i k * ξ k))

/-! ## The threshold -/

/-- Bisection radius `T = size n + 2`. -/
def thrRad (n : ℕ) : ℕ := Nat.size n + 2

/-- Taylor terms for the normal integral: `8T² + 8 size n + 16`. -/
def thrTerms (n : ℕ) : ℕ := 8 * thrRad n ^ 2 + 8 * Nat.size n + 16

/-- Bisection steps: `8 size n + T + 8`. -/
def thrSteps (n : ℕ) : ℕ := 8 * Nat.size n + thrRad n + 8

/-- Certified approximation of the Gaussian tail: `(1 - S_L(x)/S_L(T))/2`
(`S_L` = truncated Taylor series of `∫₀ˣ e^{-u²/2} du`). -/
def tailApprox (n : ℕ) (x : ℚ) : ℚ :=
  (1 - Sampler.taylorS (thrTerms n) x / Sampler.taylorS (thrTerms n) (thrRad n)) / 2

/-- The integer exponent `E = 5 den(c) + 3 num(c)`, so that `E = den(c) · (5 + 3c)`. -/
def thrExp (c : ℚ) : ℕ := 5 * c.den + 3 * c.num.toNat

/-- The bisection test `tailApprox x ≥ n^{-1/(5+3c)}`, cleared of roots:
`1 ≤ n^{den c} · max(0, tailApprox x)^E`. -/
def thrTest (c : ℚ) (n : ℕ) (x : ℚ) : Bool :=
  decide ((1 : ℚ) ≤ (n : ℚ) ^ c.den * (max 0 (tailApprox n x)) ^ thrExp c)

/-- Bisection on `[0, T]`: the bracket `(lo, hi)` after `k` steps (`lo` moves on a passed test). -/
def thrBisect (c : ℚ) (n : ℕ) : ℕ → ℚ × ℚ
  | 0 => (0, (thrRad n : ℚ))
  | k + 1 =>
    let p := thrBisect c n k
    if thrTest c n ((p.1 + p.2) / 2) then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2)

/-- The threshold `t̃`: the lower end of the final bracket. -/
def thresh (c : ℚ) (n : ℕ) : ℚ := (thrBisect c n (thrSteps n)).1

/-! ## The whole algorithm -/

/-- Coin bits per trial. -/
def trialCoins (n : ℕ) : ℕ := n * sampBits n

/-- Number of trials, `n²`. -/
def numTrials (n : ℕ) : ℕ := n ^ 2

/-- Total number of coin bits read. -/
def coinBudget (n : ℕ) : ℕ := numTrials n * trialCoins n

/-- Cardinality of a Boolean vertex set. -/
def setCard {n : ℕ} (S : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => S i = true).card

/-- The algorithm on `n` vertices with adjacency `adj`: vector coloring, threshold, `n²` trials
on disjoint coin blocks, the largest output set as a characteristic vector. -/
def algCore (c : ℚ) (n : ℕ) (adj : Fin n → Fin n → Bool) (coins : ℕ → Bool) : List ℤ :=
  let Mt := factor n (sdpOut n adj) (sampBits n)
  let t := thresh c n
  let best := (List.range (numTrials n)).foldl
    (fun (acc : Fin n → Bool) r =>
      let S := trialSet adj Mt t (sampBits n) coins (r * trialCoins n)
      if setCard acc < setCard S then S else acc) (fun _ => false)
  (List.finRange n).map fun i => if best i then 1 else 0

/-- The algorithm on an encoded graph `[n, a₀₀, a₀₁, …]` with coin sequence `coins`. -/
def alg (c : ℚ) (l : List ℤ) (coins : ℕ → Bool) : List ℤ :=
  algCore c (l.headD 0).toNat (adjOf l (l.headD 0).toNat) coins

end RecGaussColoring.Main.T15


