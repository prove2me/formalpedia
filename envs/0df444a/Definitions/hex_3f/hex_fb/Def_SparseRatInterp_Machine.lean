-- Prove2me | Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine
-- name    : SparseRatInterp_Machine
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:02:21.965853+00:00
-- url     : https://prove2.me/theorems/3ffba160-9efb-4b2e-a49d-c0fdd87d4325
-- title:
--   The algebraic RAM with blackbox queries and univariate factorization; blackbox access to fractions; polynomials in memory
-- statement:
--   **Cost model of the paper.** Field operations and auxiliary bit operations are counted; coefficient bit complexity and the cost of univariate factorization are accounted for separately. If $F$ is too small, computations take place over an extension $E/F$ with sufficiently many elements, and the blackboxes support evaluations over $E$ (Remark 1.4). Blackbox access to a fraction $f/g$ with $g\ne0$ returns $f(\alpha)/g(\alpha)$ when $g(\alpha)\ne0$ and $\bot$ when $g(\alpha)=0$ (§2).
--
--   **The machine.** `BInstr` is the instruction set of the published deterministic algebraic RAM with univariate factorization (word cells holding $w$-bit words, field cells holding elements of the computation field $K$; unit-cost word arithmetic, field arithmetic, zero test, indirect addressing, an instruction `elem` returning the $j$-th element of a fixed enumeration $e$ of $K$, and an instruction `factor` calling a univariate factorization oracle) together with one more unit-cost instruction `query j a o fl`: blackbox number $W[j]$ is asked at the point whose coordinates are the field cells $F[W[a]],F[W[a]+1],\dots$; the answer is written to field cell $o$ ($0$ for $\bot$) and word cell $fl$ becomes $1$ for a field element and $0$ for $\bot$.
--
--   `brun P fac e bb T wm fm` runs the program $P$ for at most $T$ steps from the given memories with factorization oracle `fac`, enumeration `e` and blackbox family `bb`; it returns the state at halting (`BResult`): the memories, the number of `factor` calls, the largest degree passed to `factor`, and the list of queries (blackbox index and point) in order.
--
--   **Blackboxes.** A blackbox family is a function (index, point) $\mapsto$ answer or $\bot$. `fracBox a b` gives access to the fractions $a_0/b,\dots,a_{N-1}/b$, and `polyBox f` to the polynomials $f_0,\dots,f_{N-1}$.
--
--   **Polynomials in memory.** `decodePoly n wm fm a` is the $n$-variate polynomial stored at word address $a$: $W[a]$ is the number $T$ of terms, $W[a+1]$ the field address $c$ of the coefficients, and $W[a+2+kn+i]$ the exponent of $X_i$ in term $k$; the polynomial is $\sum_{k<T}F[c+k]\,X^{\text{exponents of term }k}$. `decodePolys n wm fm a` is the list stored at $a$: $W[a]$ is its length and $W[a+1+k]$ the address of entry $k$. `polysWords`, `polysFields` are the input words and field cells of a list of explicitly given polynomials (for each one, the number of terms, then the exponent vectors; the coefficients go to the field cells).
--
--   **Formalization Note** The paper names no machine; this is the published unit-cost model `SparseLowFactors.BoundedDeg` of a neighbouring paper with the query instruction added, and all other instructions keep their published semantics. Every executed instruction, including `halt`, `factor` and `query`, costs one step, so a step bound also bounds the number of queries. A blackbox answers $\bot$ for an index out of range and reads only the first $n$ coordinates of the point. `decodePoly` does not require distinct exponent vectors or non-zero coefficients. In statements, the scalar outputs are read from word cell $0$ and the address of a polynomial or list output from word cell $0$ (`outPtr`).
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Remark 1.4 p. 2, §2 p. 7 (blackbox convention), §6 p. 19 (cost conventions)

import Mathlib
import Definitions.hex_76.hex_78.Def_SparseLowFactors_BoundedDeg_Machine

set_option autoImplicit false

/-!
# The algebraic RAM with blackbox queries, blackboxes, and polynomials in memory

A. Chuyoon, A. Shpilka, *Factoring Products of Sparse Irreducibles of Bounded Individual Degree via
Rational Interpolation*, STOC 2027 submission #569. Remark 1.4 (p. 2): "We count field operations
and auxiliary bit operations, and account separately for coefficient bit complexity. We assume that
sufficiently many evaluation elements are available. If `F` is too small, we work over an explicitly
represented finite extension `E/F` of sufficiently large size and assume that the blackboxes support
evaluations over `E`." §2 (p. 7): "Whenever we speak of blackbox access to a fraction
`R = f/g ∈ F(x)`, with `g ≠ 0`, the blackbox returns `f(α)/g(α)` when `g(α) ≠ 0`, and returns `⊥`
when `g(α) = 0`." §6 (p. 19): the cost of univariate factorization is accounted for by the factor
`T` of Theorem 2.3.

**Formalization Note.**
* **Machine.** The published deterministic algebraic RAM with univariate factorization
  `SparseLowFactors.BoundedDeg.Instr` (word cells `ℤ → BitVec w`, field cells `ℤ → K`, unit-cost
  word and field instructions, the enumeration instruction `elem`, the instruction `factor`) with
  one more unit-cost instruction, `query j a o fl`: the blackbox number `W[j]` is asked at the point
  whose coordinates are the field cells `F[W[a]], F[W[a] + 1], …`; the answer (`0` for `⊥`) is
  written to field cell `o`, and word cell `fl` is set to `1` if the answer is a field element and
  to `0` if it is `⊥`. The semantics of all other instructions is copied from the published
  `exec`.
* **Blackboxes.** A blackbox family is a function `ℕ → (ℕ → K) → Option K` (index, point, answer).
  `fracBox a b` is the family of the fractions `a_j / b`, `polyBox f` that of the polynomials
  `f_j`; both read the first `n` coordinates of the point and answer `⊥` for an index out of range.
* **Cost.** Every executed instruction is one step. The result records the number of `factor` calls,
  the largest degree passed to `factor`, and the list of queries (index and point) in order.
* **Polynomials in memory.** `decodePoly` and `decodePolys` read a polynomial, respectively a list
  of polynomials, from the memory at halting.
-/

namespace SparseRatInterp

open SparseLowFactors.BoundedDeg

/-- Instructions: those of the published machine, and the blackbox query. -/
inductive BInstr where
  | base (i : Instr)
  | query (j a o fl : ℤ)

/-- A family of blackboxes over `K`: blackbox `j` at the point `(pt 0, pt 1, …)` answers a field
element or `⊥` (`none`). -/
abbrev BlackBox (K : Type) := ℕ → (ℕ → K) → Option K

/-- The state at halting: word memory, field memory, number of `factor` calls, largest degree of a
polynomial passed to `factor`, and the queries made (blackbox index and point), in order. -/
structure BResult (K : Type) (w : ℕ) where
  wm : ℤ → BitVec w
  fm : ℤ → K
  facCalls : ℕ
  facMaxDeg : ℕ
  queries : List (ℕ × (ℕ → K))

open Classical in
/-- Run `P` from position `pc` for at most `t` steps; `some` the halting state if it halts within
`t` steps (each executed instruction, `halt` included, costs one step), `none` otherwise. -/
noncomputable def bexec {K : Type} [Field K] {w : ℕ} (P : List BInstr) (fac : FactorOracle K)
    (e : ℕ → K) (bb : BlackBox K) :
    (t pc calls md : ℕ) → (qs : List (ℕ × (ℕ → K))) → (wm : ℤ → BitVec w) → (fm : ℤ → K) →
      Option (BResult K w)
  | 0, _, _, _, _, _, _ => none
  | t + 1, pc, calls, md, qs, wm, fm =>
    let wwrite (i : ℤ) (v : BitVec w) :=
      bexec P fac e bb t (pc + 1) calls md qs (fun x => if x = i then v else wm x) fm
    let fwrite (i : ℤ) (v : K) :=
      bexec P fac e bb t (pc + 1) calls md qs wm (fun x => if x = i then v else fm x)
    match P.getD pc (.base .halt) with
    | .base (.one i) => wwrite i 1
    | .base (.add i j k) => wwrite i (wm j + wm k)
    | .base (.sub i j k) => wwrite i (wm j - wm k)
    | .base (.mul i j k) => wwrite i (wm j * wm k)
    | .base (.udiv i j k) => wwrite i (wm j / wm k)
    | .base (.umod i j k) => wwrite i (wm j % wm k)
    | .base (.load i j) => wwrite i (wm (wm j).toInt)
    | .base (.store i j) => wwrite (wm i).toInt (wm j)
    | .base (.bltz i l) =>
      bexec P fac e bb t (if (wm i).toInt < 0 then l else pc + 1) calls md qs wm fm
    | .base (.fzero i) => fwrite i 0
    | .base (.fone i) => fwrite i 1
    | .base (.fadd i j k) => fwrite i (fm j + fm k)
    | .base (.fsub i j k) => fwrite i (fm j - fm k)
    | .base (.fmul i j k) => fwrite i (fm j * fm k)
    | .base (.finv i j) => fwrite i (fm j)⁻¹
    | .base (.fload i j) => fwrite i (fm (wm j).toInt)
    | .base (.fstore i j) => fwrite (wm i).toInt (fm j)
    | .base (.fbz i l) => bexec P fac e bb t (if fm i = 0 then l else pc + 1) calls md qs wm fm
    | .base (.elem i j) => fwrite i (e (wm j).toNat)
    | .base (.factor a l wo fo) =>
      let q : Polynomial K := ∑ t ∈ Finset.range (wm l).toNat,
        Polynomial.monomial t (fm ((wm a).toInt + t))
      let ans := fac q
      bexec P fac e bb t (pc + 1) (calls + 1) (max md q.natDegree) qs
        (writeList wm (wm wo).toInt (factorWords w ans))
        (writeList fm (wm fo).toInt (factorFields ans))
    | .base .halt => some ⟨wm, fm, calls, md, qs⟩
    | .query j a o fl =>
      let pt : ℕ → K := fun s => fm ((wm a).toInt + s)
      let ans := bb (wm j).toNat pt
      bexec P fac e bb t (pc + 1) calls md (qs ++ [((wm j).toNat, pt)])
        (fun x => if x = fl then (if ans.isSome then 1 else 0) else wm x)
        (fun x => if x = o then ans.getD 0 else fm x)

/-- Run `P` on the initial memories for at most `t` steps. -/
noncomputable def brun {K : Type} [Field K] {w : ℕ} (P : List BInstr) (fac : FactorOracle K)
    (e : ℕ → K) (bb : BlackBox K) (t : ℕ) (wm : ℤ → BitVec w) (fm : ℤ → K) :
    Option (BResult K w) :=
  bexec P fac e bb t 0 0 0 [] wm fm

/-- The first `n` coordinates of a query point. -/
def ptOf {K : Type} (n : ℕ) (pt : ℕ → K) : Fin n → K := fun i => pt i

open Classical in
/-- Blackbox access to the fractions `a_0/b, …, a_{N−1}/b` (p. 7): blackbox `j < N` answers
`a_j(α)/b(α)` when `b(α) ≠ 0` and `⊥` when `b(α) = 0`. -/
noncomputable def fracBox {K : Type} [Field K] {n N : ℕ} (a : Fin N → MvPolynomial (Fin n) K)
    (b : MvPolynomial (Fin n) K) : BlackBox K :=
  fun j pt =>
    if h : j < N then
      (if MvPolynomial.eval (ptOf n pt) b = 0 then none
       else some (MvPolynomial.eval (ptOf n pt) (a ⟨j, h⟩) / MvPolynomial.eval (ptOf n pt) b))
    else none

/-- Blackbox access to the polynomials `f_0, …, f_{N−1}`: blackbox `j < N` answers `f_j(α)`. -/
noncomputable def polyBox {K : Type} [Field K] {n N : ℕ} (f : Fin N → MvPolynomial (Fin n) K) :
    BlackBox K :=
  fun j pt => if h : j < N then some (MvPolynomial.eval (ptOf n pt) (f ⟨j, h⟩)) else none

/-- A polynomial in `n` variables in memory at word address `a`: `W[a]` is the number `T` of
terms, `W[a + 1]` the field address `c` of the coefficients, and `W[a + 2 + k n + i]` the exponent
of `X_i` in term `k`; the polynomial is `Σ_{k < T} F[c + k] X^{exponents of term k}`. -/
noncomputable def decodePoly {K : Type} [Field K] {w : ℕ} (n : ℕ) (wm : ℤ → BitVec w)
    (fm : ℤ → K) (a : ℤ) : MvPolynomial (Fin n) K :=
  ∑ k ∈ Finset.range (wm a).toNat,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i : Fin n => (wm (a + 2 + (k : ℤ) * n + i)).toNat)
      (fm ((wm (a + 1)).toInt + k))

/-- A list of polynomials in `n` variables in memory at word address `a`: `W[a]` is its length and
`W[a + 1 + k]` the word address of entry `k`. -/
noncomputable def decodePolys {K : Type} [Field K] {w : ℕ} (n : ℕ) (wm : ℤ → BitVec w)
    (fm : ℤ → K) (a : ℤ) : List (MvPolynomial (Fin n) K) :=
  (List.range (wm a).toNat).map fun k => decodePoly n wm fm (wm (a + 1 + k)).toInt

/-- Input words of a list of explicitly given polynomials in `n` variables: for each polynomial in
turn, the number of its terms followed by their exponent vectors (the published `sparseWords` with
an empty header). -/
def polysWords {n : ℕ} {F : Type} (ts : List (List (F × (Fin n → ℕ)))) : List ℤ :=
  ts.flatMap fun t => sparseWords [] t

/-- Input field cells of a list of explicitly given polynomials over `F`, run over `K ⊇ F`: the
coefficients of each polynomial in turn (the published `sparseFields`). -/
def polysFields {n : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K]
    (ts : List (List (F × (Fin n → ℕ)))) : List K :=
  ts.flatMap fun t => sparseFields t

end SparseRatInterp


