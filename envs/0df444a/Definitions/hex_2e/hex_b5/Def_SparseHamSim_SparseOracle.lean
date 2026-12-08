-- Prove2me | Definitions.hex_2e.hex_b5.Def_SparseHamSim_SparseOracle
-- name    : SparseHamSim_SparseOracle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:54.841731+00:00
-- url     : https://prove2.me/theorems/2eb534b5-ac7d-5f25-8712-865f3192d4dd
-- title:
--   Problem 2 sparse access, 1-sparseness, classical query procedures, $\log^* n$ and $z_n$
-- statement:
--   **Problem 2** (p. 2). $H$ acts on a space with basis $V$ (in Lemma 2 the $n$-bit integers $\{0,1\}^n$) and has at most $d$ nonzero entries in each column. A black box $f$ for $H$ satisfies: for each $x$, if the nonzero entries of column $x$ are at the distinct positions $y_1,\dots,y_{d'}$ ($d'\le d$, any order), then $f(x,i)=(y_i,H_{x,y_i})$ for $i\le d'$ and $f(x,i)=(x,0)$ for $i>d'$.
--
--   $H$ is **1-sparse** if it has at most one nonzero entry in each row and in each column (p. 6).
--
--   A **query procedure** is a deterministic adaptive classical decision tree: it returns a result, or asks a query $q$ and continues according to the answer. Its output and its number of queries against an oracle are defined by running it. Computation between queries is free.
--
--   $\log^* n=\min\{r:\log_2^{(r)}n<2\}$ (iterated base-2 logarithm, p. 2), and $z_n$ is the number of iterations of $l\mapsto 2\lceil\log_2 l\rceil$, started at $l=2n$, needed to reach $l\le 6$ (p. 6).
--
--   **Formalization Note** The neighbour index $i$ runs over $0,\dots,d-1$. For Hermitian $H$ the nonzero positions of row $x$ and column $x$ coincide.
-- source:
--   Berry, Ahokas, Cleve, Sanders, Efficient quantum algorithms for simulating sparse Hamiltonians, arXiv:quant-ph/0508139v2, Problem 2, p. 2; Theorem 2, p. 2 (log* n); Section V, pp. 6–7

import Mathlib

/-!
# Sparse access (Problem 2), 1-sparseness, classical query procedures, `log* n` and `z_n`

Berry, Ahokas, Cleve, Sanders, arXiv:quant-ph/0508139v2, Problem 2 (p. 2), Theorem 2's
definition of `log* n` (p. 2), Section V (pp. 6–7).

* Rows and columns are indexed by a finite type `V`; in Lemma 2 `V = Fin (2^n)`, the `n`-bit
  integers `{0,1}^n` with their integer order.
* The paper's neighbour index `i ∈ {1, …, d}` is `i : Fin d` (`0, …, d−1`).
* `IsSparseOracle H d f` is Problem 2's black box: for every `x` there is `d' ≤ d` such that
  `f(x, i) = (y_i, H_{x,y_i})` for `i < d'`, where `y_0, …, y_{d'−1}` are the distinct positions of
  the nonzero entries of `H` in column (equivalently, for Hermitian `H`, row) `x`, listed in an
  arbitrary order, and `f(x, i) = (x, 0)` for `i ≥ d'`. In particular `H` has at most `d`
  nonzero entries in each column.
* `QueryProc Q A R` is a deterministic adaptive classical query procedure (a decision tree):
  it either returns a result, or asks a query `q : Q` and continues with a procedure chosen from
  the answer `a : A`. `run P f` is its output against the oracle `f`, `cost P f` the number of
  queries it makes against `f`. Computation between queries is unrestricted and free.
-/

namespace SparseHamSim

/-- Problem 2 (p. 2): `f` is a black box for `H` with at most `d` nonzero entries per column. -/
def IsSparseOracle {V : Type*} (H : Matrix V V ℂ) (d : ℕ) (f : V → Fin d → V × ℂ) : Prop :=
  ∀ x : V, ∃ d' : ℕ, d' ≤ d ∧
    (∀ i : Fin d, i.val < d' → H x (f x i).1 ≠ 0 ∧ (f x i).2 = H x (f x i).1) ∧
    (∀ i : Fin d, d' ≤ i.val → f x i = (x, 0)) ∧
    (∀ i i' : Fin d, i.val < d' → i'.val < d' → (f x i).1 = (f x i').1 → i = i') ∧
    (∀ y : V, H x y ≠ 0 → ∃ i : Fin d, i.val < d' ∧ (f x i).1 = y)

/-- `H` is 1-sparse: at most one nonzero entry in each row and in each column (p. 6). -/
def IsOneSparse {V : Type*} (H : Matrix V V ℂ) : Prop :=
  (∀ x y y' : V, H x y ≠ 0 → H x y' ≠ 0 → y = y') ∧
    (∀ x x' y : V, H x y ≠ 0 → H x' y ≠ 0 → x = x')

/-- A deterministic adaptive classical query procedure with queries in `Q`, answers in `A`,
results in `R` (a decision tree). -/
inductive QueryProc (Q A R : Type) : Type
  | done : R → QueryProc Q A R
  | ask : Q → (A → QueryProc Q A R) → QueryProc Q A R

namespace QueryProc

variable {Q A R : Type}

/-- The result of the procedure run against the oracle `f`. -/
def run : QueryProc Q A R → (Q → A) → R
  | done r, _ => r
  | ask q k, f => run (k (f q)) f

/-- The number of queries the procedure makes when run against the oracle `f`. -/
def cost : QueryProc Q A R → (Q → A) → ℕ
  | done _, _ => 0
  | ask q k, f => cost (k (f q)) f + 1

end QueryProc

/-- `log* n = min {r | log₂^{(r)} n < 2}`, the `r`-fold iterated base-2 logarithm (Theorem 2,
p. 2). Real `log₂`; before the least such `r` every iterate is `≥ 2`, so no junk value of the
logarithm enters. `log* 1 = 0`, `log* 2 = log* 3 = 1`, `log* 4 = 2`. -/
noncomputable def logStar (n : ℕ) : ℕ :=
  sInf {r : ℕ | (Real.logb 2)^[r] (n : ℝ) < 2}

/-- `z_n` (proof of Lemma 2, p. 6): the number of times the map `l ↦ 2⌈log₂ l⌉` must be iterated,
starting at `l = 2n`, to obtain `6` or less. (Used in the paper's proof only; recorded for the
query count `2(z_n + 2)`.) -/
noncomputable def zn (n : ℕ) : ℕ :=
  sInf {r : ℕ | (fun l : ℕ => 2 * Nat.clog 2 l)^[r] (2 * n) ≤ 6}

end SparseHamSim


