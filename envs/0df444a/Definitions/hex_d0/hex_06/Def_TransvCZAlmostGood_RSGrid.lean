-- Prove2me | Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid
-- name    : TransvCZAlmostGood_RSGrid
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:17.595799+00:00
-- url     : https://prove2.me/theorems/d0062a3d-2870-5ac9-b7b1-f1e6b4419303
-- title:
--   Punctured Reed–Solomon codes, Schur products and ε-closed subsets of the grid
-- statement:
--   Throughout, $\mathbb F_q$ is a finite field of characteristic $2$ and $[n]^t$ is the grid of $t$-tuples.
--
--   1. **Punctured RS code.** For distinct points $x_1,\dots,x_n\in\mathbb F_q$, $\mathrm{RS}_q(E,m)$ is the span of the evaluation vectors of $1,X,\dots,X^{m-1}$, i.e. the row space of the $m\times n$ Vandermonde matrix. The tensor code $C_1\otimes\cdots\otimes C_t$ of RS codes of dimension $m$ is the set of evaluations on $[n]^t$ of polynomials of degree at most $m-1$ in each variable.
--   2. **Schur product.** $C\ast D$ is the span of the componentwise products; $C^{\ast r}$ is the $r$-fold product. $C^\times$ denotes $C$ or $C^\perp$.
--   3. **Grid quantities.** $\Delta(M)$ is the largest size of $M\cap\ell$ over axis-parallel lines $\ell$, $\Sigma(M)$ the largest coordinate slice of $M\subseteq[n]^3$, $D_2=\min\{d:\binom{d+1}{2}\ge s\}$, $D_3=\min\{d:\binom{d+2}{3}\ge s\}$.
--   4. **$\epsilon$-closed sets.** $M$ is $\epsilon$-closed if every axis-parallel line is contained in $M$ or meets $M$ in fewer than $\epsilon n$ points. $L(M)$ is the set of full lines of $M$, $M'=M\setminus L(M)$; for $M\subseteq[n]^3$: cross sections, sectional graphs $G_j$, the dense part $L_{\mathrm{dense}}(M)$ built from the maximal index sets $I_j$, and $L_{\mathrm{cross}}(M)$, the intersection points of two full lines in sparse position.
--   5. **Conditions** (4.2), (4.36), (4.21), (4.49), (4.75), the conclusions of Lemmas 4.2 and 4.5 as properties of evaluation sets, and the uniform distribution on $t$-tuples of $n$-element subsets of $\mathbb F_q$.
--
--   **Formalization Note** Tensor codes, the dual tensor product code, product expansion and extendability are the published `RandProdExp.TwoSided` definitions (same conventions as Definitions 2.15–2.19 with $n_i=n$). In (4.21) and (4.49) the integer roundings that the paper omits (p. 19) are restored with ceilings. $D_2,D_3$ are minima over $d\in\mathbb N$.
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Definitions 2.15–2.23, p. 7–8; Section 4, eqs. (4.1)–(4.2), (4.21), (4.36)–(4.37), (4.49), (4.60)–(4.68), (4.75), pp. 17–26; Theorem 1.2, p. 3

import Mathlib
import Definitions.hex_2f.hex_20.Def_RandProdExp_TwoSided_Codes

namespace TransvCZAlmostGood

open Classical RandProdExp.TwoSided

variable {F : Type} [Field F]

/-- The **punctured Reed–Solomon code** `RS_q(E, m) ⊆ F^n` (Li–Li–Liu, arXiv:2604.01874v2, p. 3 and
eq. (4.1), p. 17): the evaluations at the points `x_1, …, x_n` of `E` of the polynomials spanned by
`1, X, …, X^{m-1}`, i.e. the row space of the `m × n` Vandermonde matrix. (The points are assumed
distinct in every statement that uses it.) -/
def rsCode {n : ℕ} (x : Fin n → F) (m : ℕ) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun j : Fin m => fun a => x a ^ (j : ℕ))

/-- The **Schur product** `C₁ ∗ C₂` (below Definition 2.23, p. 8): the span of all componentwise
products `c₁ ∗ c₂` with `c_i ∈ C_i`. -/
def schur {n : ℕ} (C D : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  Submodule.span F {v | ∃ c ∈ C, ∃ d ∈ D, v = fun a => c a * d a}

/-- The **`r`-fold Schur product** `C^{∗r} = C ∗ ⋯ ∗ C` (`r ≥ 1` factors; the empty product `r = 0`
is the span of the all-ones vector). -/
def schurPow {n : ℕ} (C : Submodule F (Fin n → F)) : ℕ → Submodule F (Fin n → F)
  | 0 => Submodule.span F {fun _ => 1}
  | r + 1 => schur (schurPow C r) C

/-- The diagonal scaling `D = diag(λ_1, …, λ_n)` acting on `F^n` (Lemma 4.9). -/
def diagMap {n : ℕ} (lam : Fin n → F) : (Fin n → F) →ₗ[F] (Fin n → F) :=
  LinearMap.pi fun a => lam a • LinearMap.proj a

/-- A code or its dual: `C^× = C` (`b = false`) or `C^⊥` (`b = true`), duals for the standard dot
product. -/
noncomputable def codeOrDual {n : ℕ} (b : Bool) (C : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  if b then GoodQLTC.dualCode C else C

/-- Evaluation at the grid point `a ∈ [n]^t` of the polynomial `Σ_i c_i Π_j X_j^{i_j}` with degree at
most `m - 1` in each variable, using the evaluation sets `x_j = (x_{j,1}, …, x_{j,n})`:
`Σ_i c_i Π_j x_{j, a_j}^{i_j}`. Its range over all `c` is the tensor product code
`RS(x_1, m) ⊗ ⋯ ⊗ RS(x_t, m)` (eq. (4.1) and the sentence after it). -/
def tensorEval {t n m : ℕ} (x : Fin t → Fin n → F) (c : (Fin t → Fin m) → F)
    (a : Fin t → Fin n) : F :=
  ∑ i, c i * ∏ j, x j (a j) ^ (i j : ℕ)

/-- `Δ(M)`: the maximal size of `M ∩ ℓ` over the axis-parallel lines `ℓ` of `[n]^t` (p. 17, 21). -/
noncomputable def maxLine {t n : ℕ} (M : Set (Fin t → Fin n)) : ℕ :=
  Finset.univ.sup fun p : Fin t × (Fin t → Fin n) => (M ∩ axisLine p.1 p.2).ncard

/-- `Σ(M)`: the maximal size of a coordinate slice `{x ∈ M : x_j = a}` of `M ⊆ [n]^3` (p. 21). -/
noncomputable def maxSlice {n : ℕ} (M : Set (Fin 3 → Fin n)) : ℕ :=
  Finset.univ.sup fun p : Fin 3 × Fin n => (M ∩ {x | x p.1 = p.2}).ncard

/-- `D_2 = min{d : binom(d+1, 2) ≥ s}` (p. 17, with `s = |M|`; the set is nonempty, `d = s` works). -/
noncomputable def D2 (s : ℕ) : ℕ := sInf {d : ℕ | s ≤ (d + 1).choose 2}

/-- `D_3 = min{d : binom(d+2, 3) ≥ s}` (eq. (4.37), p. 21; the set is nonempty, `d = s` works). -/
noncomputable def D3 (s : ℕ) : ℕ := sInf {d : ℕ | s ≤ (d + 2).choose 3}

/-- **`ϵ`-closed set** (Definition 2.21, p. 8): every axis-parallel line `ℓ` is either contained in
`M` or meets it in fewer than `ϵ n` points (`M` equals its `ϵ`-closure). -/
def EpsClosed {t n : ℕ} (ε : ℝ) (M : Set (Fin t → Fin n)) : Prop :=
  ∀ (j : Fin t) (x : Fin t → Fin n), axisLine j x ⊆ M ∨ ((M ∩ axisLine j x).ncard : ℝ) < ε * n

/-- The union of the full lines `L(M)` of `M` (the axis-parallel lines contained in `M`). -/
def lineUnion {t n : ℕ} (M : Set (Fin t → Fin n)) : Set (Fin t → Fin n) :=
  ⋃ (j : Fin t) (x : Fin t → Fin n) (_ : axisLine j x ⊆ M), axisLine j x

/-- `M' = M ∖ L(M)`: the points of `M` on no full line of `M` (p. 19). -/
def sparsePart {t n : ℕ} (M : Set (Fin t → Fin n)) : Set (Fin t → Fin n) := M \ lineUnion M

/-- The cross section `{q ∈ [n]^2 : (q with a inserted at coordinate j) ∈ M}` of `M ⊆ [n]^3` normal
to the `j`-th direction at height `a`. -/
def crossSection {n : ℕ} (j : Fin 3) (a : Fin n) (M : Set (Fin 3 → Fin n)) : Set (Fin 2 → Fin n) :=
  {q | Fin.insertNth j a q ∈ M}

/-- The **sectional graph** `G_j` of full lines in the `j`-th direction (eqs. (4.64)–(4.66)): the
points `q ∈ [n]^2` (the coordinates other than `j`) such that the whole line in direction `j` through
`q` lies in `M`. -/
def sectionalGraph {n : ℕ} (j : Fin 3) (M : Set (Fin 3 → Fin n)) : Set (Fin 2 → Fin n) :=
  {q | ∀ a : Fin n, Fin.insertNth j a q ∈ M}

/-- `I_j`: the maximal set of heights such that the hyperplanes `{x : x_j = a}`, `a ∈ I_j`, are
contained in `L(M)` (eq. (4.60)). -/
def denseIdx {n : ℕ} (j : Fin 3) (M : Set (Fin 3 → Fin n)) : Set (Fin n) :=
  {a | ∀ x : Fin 3 → Fin n, x j = a → x ∈ lineUnion M}

/-- `L_dense(M) = (I_1 × [n] × [n]) ∪ ([n] × I_2 × [n]) ∪ ([n] × [n] × I_3)` (eq. (4.61)). -/
def densePart {n : ℕ} (M : Set (Fin 3 → Fin n)) : Set (Fin 3 → Fin n) :=
  {x | ∃ j, x j ∈ denseIdx j M}

/-- A full line of `M` in **sparse position**: contained in `M` but not in `L_dense(M)`
(eq. (4.62)). -/
def IsSparseLine {n : ℕ} (M : Set (Fin 3 → Fin n)) (j : Fin 3) (x : Fin 3 → Fin n) : Prop :=
  axisLine j x ⊆ M ∧ ¬ axisLine j x ⊆ densePart M

/-- `L_cross(M)`: the intersection points of two (distinct) full lines of `M` in sparse position
(eq. (4.68)). -/
def crossPart {n : ℕ} (M : Set (Fin 3 → Fin n)) : Set (Fin 3 → Fin n) :=
  {p | ∃ (j₁ j₂ : Fin 3) (x₁ x₂ : Fin 3 → Fin n), IsSparseLine M j₁ x₁ ∧ IsSparseLine M j₂ x₂ ∧
    axisLine j₁ x₁ ≠ axisLine j₂ x₂ ∧ p ∈ axisLine j₁ x₁ ∧ p ∈ axisLine j₂ x₂}

/-- Condition (4.2): `(Δ(M) - 1) + D_2 ≤ m - 1` with `D_2` computed from `|M|` (p. 17). -/
noncomputable def Cond42 {n : ℕ} (m : ℕ) (M : Set (Fin 2 → Fin n)) : Prop :=
  ((maxLine M : ℤ) - 1) + D2 M.ncard ≤ (m : ℤ) - 1

/-- Condition (4.36): `2((Δ(M) - 1) + D_2) + D_3 ≤ m - 1` with `D_2` from the maximal slice size
`Σ(M)` and `D_3` from `|M|` (p. 21). -/
noncomputable def Cond436 {n : ℕ} (m : ℕ) (M : Set (Fin 3 → Fin n)) : Prop :=
  2 * (((maxLine M : ℤ) - 1) + D2 (maxSlice M)) + D3 M.ncard ≤ (m : ℤ) - 1

/-- Condition (4.21), with the integer roundings the paper omits restored (p. 19: "we should take
the smallest integers greater than each of these numbers"):
`(⌈ϵn⌉ - 1) + ⌈√(2ϵ) n⌉ + ⌈ϵn⌉ ≤ m - 1`. -/
noncomputable def Cond421 (ε : ℝ) (n m : ℕ) : Prop :=
  (⌈ε * n⌉ - 1) + ⌈Real.sqrt (2 * ε) * n⌉ + ⌈ε * n⌉ ≤ (m : ℤ) - 1

/-- Condition (4.49), with the integer roundings restored as in (4.21):
`2(⌈ϵn⌉ + ⌈√(2ϵ) n⌉) + ⌈(6ϵ)^{1/3} n⌉ + 2[(⌈ϵn⌉ - 1) + ⌈√(2ϵ) n⌉ + ⌈ϵn⌉] ≤ m - 1`. -/
noncomputable def Cond449 (ε : ℝ) (n m : ℕ) : Prop :=
  2 * (⌈ε * n⌉ + ⌈Real.sqrt (2 * ε) * n⌉) + ⌈(6 * ε) ^ ((1 : ℝ) / 3) * n⌉ +
      2 * ((⌈ε * n⌉ - 1) + ⌈Real.sqrt (2 * ε) * n⌉ + ⌈ε * n⌉) ≤ (m : ℤ) - 1

/-- Condition (4.75): `23ϵ + 4√(6ϵ) + (18ϵ)^{1/3} + √(2ϵ) ≤ ν` (p. 26). -/
noncomputable def Cond475 (ε ν : ℝ) : Prop :=
  23 * ε + 4 * Real.sqrt (6 * ε) + (18 * ε) ^ ((1 : ℝ) / 3) + Real.sqrt (2 * ε) ≤ ν

/-- A point-interpolating codeword: a polynomial of degree at most `m - 1` in each variable (a
codeword of the tensor Reed–Solomon code on the evaluation sets `x`) whose evaluation is nonzero at
`p` and vanishes at every other point of `M`. -/
def PointInterp {t n : ℕ} (x : Fin t → Fin n → F) (m : ℕ) (M : Set (Fin t → Fin n))
    (p : Fin t → Fin n) : Prop :=
  ∃ c : (Fin t → Fin m) → F, tensorEval x c p ≠ 0 ∧ ∀ y ∈ M, y ≠ p → tensorEval x c y = 0

/-- The conclusion of Lemma 4.2 for the evaluation sets `x_0 = y`, `x_1 = z` and dimension `m`: for
every `ϵ` satisfying (4.21), every `ϵ`-closed `M ⊆ [n]^2` and every `p ∈ M'`, a point-interpolating
codeword exists. -/
def Lemma42Prop {n : ℕ} (x : Fin 2 → Fin n → F) (m : ℕ) : Prop :=
  ∀ ε : ℝ, Cond421 ε n m → ∀ M : Set (Fin 2 → Fin n), EpsClosed ε M →
    ∀ p ∈ sparsePart M, PointInterp x m M p

/-- The conclusion of Lemma 4.5 for the evaluation sets `x_0, x_1, x_2` and dimension `m`: for every
`ϵ` satisfying (4.49), every `ϵ`-closed `M ⊆ [n]^3` and every `p ∈ M'`, a point-interpolating
codeword exists. -/
def Lemma45Prop {n : ℕ} (x : Fin 3 → Fin n → F) (m : ℕ) : Prop :=
  ∀ ε : ℝ, Cond449 ε n m → ∀ M : Set (Fin 3 → Fin n), EpsClosed ε M →
    ∀ p ∈ sparsePart M, PointInterp x m M p

/-- Evaluation sets **obtained in Lemma 4.5** for code dimension `m` (proof of Lemma 4.5, p. 22–23:
the sets are chosen to satisfy the conclusions of Lemma 4.2, on every pair of coordinates, and of
Lemma 4.5 simultaneously, with the row sizes of the Vandermonde matrices, hence the degrees of the
interpolating polynomials, controlled by `ϵ` rather than by `m`). The degree control is encoded by
requiring both conclusions for every degree bound `m' ≤ m`: for every `ϵ` and every `m'` with
(4.21) (resp. (4.49)) the interpolating polynomial has degree at most `m' - 1` in each variable.
The proof of Lemma 4.7 uses these lower-degree polynomials ((4.93), (4.95), (4.99), (4.105)). -/
def Lemma45Sets {n : ℕ} (x : Fin 3 → Fin n → F) (m : ℕ) : Prop :=
  ∀ m' ≤ m, Lemma45Prop x m' ∧ ∀ i j : Fin 3, i < j → Lemma42Prop ![x i, x j] m'

/-- The punctured RS code `RS_q(E, m)` of an `n`-element evaluation set `E ⊆ F`, its points listed in
an arbitrary fixed order (product expansion and extendability do not depend on the order). -/
noncomputable def rsOfSet {n : ℕ} (E : {E : Finset F // E.card = n}) (m : ℕ) :
    Submodule F (Fin n → F) :=
  rsCode (fun a => (E.1.equivFin.symm (Fin.cast E.2.symm a) : F)) m

/-- The probability of an event when `E_1, …, E_t` are sampled independently and uniformly among
the `n`-element subsets of the finite field `F` (Theorem 1.2): the uniform counting measure on
`(n-subsets)^t`. -/
noncomputable def setProb (F : Type) [Fintype F] (t n : ℕ)
    (ev : (Fin t → {E : Finset F // E.card = n}) → Prop) : ℝ :=
  (Fintype.card {ω : Fin t → {E : Finset F // E.card = n} // ev ω} : ℝ) /
    (Fintype.card (Fin t → {E : Finset F // E.card = n}) : ℝ)

end TransvCZAlmostGood


