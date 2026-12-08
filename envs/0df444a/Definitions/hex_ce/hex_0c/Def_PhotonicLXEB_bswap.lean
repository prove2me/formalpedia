-- Prove2me | Definitions.hex_ce.hex_0c.Def_PhotonicLXEB_bswap
-- name    : PhotonicLXEB_bswap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:05.335398+00:00
-- url     : https://prove2.me/theorems/ce0c4ce2-8df4-5ada-abff-753a1c8ff877
-- title:
--   Two copies, bosonic swap operators $\mathbb S_q$ and the partial trace over particles
-- statement:
--   - $(\mathbb C^m)^{\otimes n}\otimes(\mathbb C^m)^{\otimes n}=(\mathbb C^m)^{\otimes2n}$ with factors $1,\dots,n$ forming copy 1; `otimes X Y` is $X\otimes Y$.
--   - $\mathbb F_{i,j}$ swaps tensor factors $i$ and $j$.
--   - $\mathbb S_q=P_{\mathrm{sym}}^{\otimes2}\big(\prod_{i=1}^q\mathbb F_{i,i+n}\big)P_{\mathrm{sym}}^{\otimes2}$ (Eq. (25) = (A17)); $\mathbb S_0=P_{\mathrm{sym}}^{\otimes2}$.
--   - $\operatorname{Tr}_{n-q}$ is the published `marginal q` (trace over the last $n-q$ factors).
--
--   **Formalization Note** The paper's $\mathbb S_q:\mathrm{Sym}^n(\mathbb C^m)^{\otimes2}\to\mathrm{Sym}^n(\mathbb C^m)^{\otimes2}$ is written as an operator on $(\mathbb C^m)^{\otimes2n}$ that vanishes on the orthogonal complement of $\mathrm{Sym}^n\otimes\mathrm{Sym}^n$. Lemma 1(b) proves the paper's defining identity (24) for this operator.
-- source:
--   arXiv:2604.15258v2, Eqs. (24)-(25), p. 10; Eq. (A17), p. 28

import Mathlib
import Definitions.hex_20.hex_4d.Def_PhotonicLXEB_fockVec
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal

namespace PhotonicLXEB

/-!
# Two copies, the bosonic swap operator `S_q` and the partial trace over particles

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Eqs. (24)–(25), p. 10;
Eq. (A17), p. 28.

* Two copies: `(ℂ^m)^{⊗n} ⊗ (ℂ^m)^{⊗n} = (ℂ^m)^{⊗2n}`, the first `n` tensor factors forming copy 1.
  `otimes X Y` is `X ⊗ Y` on the mode tuples `Fin (2n) → Fin m`; `X^{⊗2} = otimes X X`.
* `swapF i j = F_{i,j}`, the swap of the `i`-th and `j`-th tensor factors of `(ℂ^m)^{⊗2n}`.
* `bswap m n q = S_q = P_sym^{⊗2} (∏_{i=1}^{q} F_{i,i+n}) P_sym^{⊗2}` (Eq. (25) = (A17)); with
  0-based factors the product is over `i = 0, …, q − 1` of the swaps of factors `i` and `i + n`
  (disjoint transpositions; the product is taken as a list product). `S_q` is an operator on
  `(ℂ^m)^{⊗2n}` vanishing outside `Sym^n(ℂ^m)^{⊗2}`, i.e. the paper's
  `S_q : Sym^n(ℂ^m)^{⊗2} → Sym^n(ℂ^m)^{⊗2}` extended by `0`. `S_0 = P_sym^{⊗2}`, the identity of
  `Sym^n(ℂ^m)^{⊗2}`. (`q` is used for `0 ≤ q ≤ n`; the product index is capped at `min q n`.)
* `Tr_{n−q}(X)`, the partial trace of an operator on `(ℂ^m)^{⊗n}` over `n − q` particles, is the
  published `ArgmaxDeFinetti.Supplement.marginal q X` (trace over the last `n − q` tensor factors,
  keeping the first `q`; an operator on `(ℂ^m)^{⊗q}`, used for `q ≤ n`). For operators supported on
  `Sym^n(ℂ^m)` the choice of the traced factors does not matter.
-/

open Matrix

/-- The first copy's mode tuple: factors `0, …, n − 1` of `(ℂ^m)^{⊗2n}`. -/
def fstHalf {m n : ℕ} (i : Tup m (2 * n)) : Tup m n := fun a => i ⟨a, by omega⟩

/-- The second copy's mode tuple: factors `n, …, 2n − 1` of `(ℂ^m)^{⊗2n}`. -/
def sndHalf {m n : ℕ} (i : Tup m (2 * n)) : Tup m n := fun a => i ⟨n + a, by omega⟩

/-- `X ⊗ Y` on `(ℂ^m)^{⊗n} ⊗ (ℂ^m)^{⊗n} = (ℂ^m)^{⊗2n}`. -/
def otimes {m n : ℕ} (X Y : Op m n) : Op m (2 * n) :=
  Matrix.of fun i j => X (fstHalf i) (fstHalf j) * Y (sndHalf i) (sndHalf j)

/-- `F_{i,j}`: the swap of tensor factors `i` and `j`. -/
def swapF {m t : ℕ} (i j : Fin t) : Op m t := permOp (Equiv.swap i j)

/-- `∏_{i=1}^{q} F_{i,i+n}` on `(ℂ^m)^{⊗2n}` (0-based: factors `i` and `i + n`, `i < q`). -/
def swapProd (m n q : ℕ) : Op m (2 * n) :=
  ((List.finRange (min q n)).map fun i : Fin (min q n) =>
    swapF (m := m) (⟨i, by have := i.isLt; omega⟩ : Fin (2 * n))
      ⟨i + n, by have := i.isLt; omega⟩).prod

/-- The bosonic swap operator `S_q = P_sym^{⊗2} (∏_{i=1}^{q} F_{i,i+n}) P_sym^{⊗2}` (Eq. (25)). -/
noncomputable def bswap (m n q : ℕ) : Op m (2 * n) :=
  otimes (symProj m n) (symProj m n) * swapProd m n q * otimes (symProj m n) (symProj m n)

end PhotonicLXEB


