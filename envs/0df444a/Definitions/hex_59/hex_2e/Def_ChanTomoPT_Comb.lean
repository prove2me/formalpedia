-- Prove2me | Definitions.hex_59.hex_2e.Def_ChanTomoPT_Comb
-- name    : ChanTomoPT_Comb
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:48.600625+00:00
-- url     : https://prove2.me/theorems/592ea63a-ebcf-54a8-ac0e-62933bda31f6
-- title:
--   Deterministic and probabilistic quantum combs (Definitions 2.5, 2.6)
-- statement:
--   A deterministic $n$-comb on $(H_0,\dots,H_{2n-1})$ is a positive semidefinite $X$ on $\bigotimes_j H_j$ with operators $X^{(n)}=X,\dots,X^{(0)}=1$ such that $\operatorname{tr}_{H_{2j-1}}X^{(j)}=I_{H_{2j-2}}\otimes X^{(j-1)}$ for $1\le j\le n$ (Eq. (5)). A probabilistic $n$-comb is a positive semidefinite $X\le Y$ for some deterministic $n$-comb $Y$. Also: $\operatorname{tr}_{H_{2m+1}}X$ and $I_{H_{2m}}\otimes Y$ as operators on $(\bigotimes_{i<2m}H_i)\otimes H_{2m}$.
--
--   **Formalization Note** $H_{2j}=\mathbb C^{a_j}$, $H_{2j+1}=\mathbb C^{b_j}$; a $0$-comb is the scalar $1$ (deterministic) or a scalar in $[0,1]$ (probabilistic).
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Definitions 2.5 and 2.6, p. 15

import Mathlib

open Matrix
open scoped ComplexOrder

namespace ChanTomoPT

/-!
# Deterministic and probabilistic quantum combs (Definitions 2.5 and 2.6)

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, §2.2, Definitions 2.5–2.6, p. 15.

An `n`-comb lives on a sequence of `2n` Hilbert spaces `(H_0, H_1, …, H_{2n−1})`. We group them
in pairs `(H_{2j}, H_{2j+1})`, `j = 0, …, n−1`, and write `H_{2j} = ℂ^{a j}`, `H_{2j+1} = ℂ^{b j}`
(`a, b : ℕ → ℕ` the dimensions). A basis vector of `⊗_{i<2k} H_i` is a tuple
`x : (j : Fin k) → Fin (a j) × Fin (b j)`.
-/

/-- Basis index of `H_0 ⊗ ⋯ ⊗ H_{2k−1}` with `H_{2j} = ℂ^{a j}`, `H_{2j+1} = ℂ^{b j}`. -/
abbrev CombIdx (a b : ℕ → ℕ) (k : ℕ) : Type := (j : Fin k) → Fin (a j) × Fin (b j)

/-- **Deterministic `n`-comb** (Definition 2.5, p. 15): `X ⪰ 0` on `⊗_{i<2n} H_i` and there are
operators `X^{(n)} = X, X^{(n−1)}, …, X^{(1)}, X^{(0)} = 1` with
`tr_{H_{2j−1}} X^{(j)} = I_{H_{2j−2}} ⊗ X^{(j−1)}` for `1 ≤ j ≤ n` (Eq. (5)).

**Formalization Note.** `Ξ k` is `X^{(k)}` on `⊗_{i<2k} H_i`; the condition is written for
`j = k + 1`, `0 ≤ k < n`: summing the last output index `v ∈ H_{2k+1}` gives the identity on the
last input `H_{2k}` times `Ξ k`. `Ξ k` for `k > n` is unconstrained. For `n = 0` the comb is the
scalar `1` (`X^{(0)} = 1`). -/
def IsDetComb (a b : ℕ → ℕ) (n : ℕ) (X : Matrix (CombIdx a b n) (CombIdx a b n) ℂ) : Prop :=
  X.PosSemidef ∧ ∃ Ξ : (k : ℕ) → Matrix (CombIdx a b k) (CombIdx a b k) ℂ,
    Ξ n = X ∧ Ξ 0 = 1 ∧
    ∀ k < n, ∀ (p p' : CombIdx a b k) (u u' : Fin (a k)),
      ∑ v : Fin (b k),
          Ξ (k + 1) (Fin.snoc (α := fun j : Fin (k + 1) => Fin (a j) × Fin (b j)) p (u, v))
            (Fin.snoc (α := fun j : Fin (k + 1) => Fin (a j) × Fin (b j)) p' (u', v)) =
        (if u = u' then 1 else 0) * Ξ k p p'

/-- **Probabilistic `n`-comb** (Definition 2.6, p. 15): `X ⪰ 0` with `X ≤ Y` for some
deterministic `n`-comb `Y`. For `n = 0` this is a real scalar `0 ≤ X ≤ 1`. -/
def IsProbComb (a b : ℕ → ℕ) (n : ℕ) (X : Matrix (CombIdx a b n) (CombIdx a b n) ℂ) : Prop :=
  X.PosSemidef ∧ ∃ Y, IsDetComb a b n Y ∧ (Y - X).PosSemidef

/-- `tr_{H_{2m+1}} X` for an operator `X` on `⊗_{i<2(m+1)} H_i`: an operator on
`(⊗_{i<2m} H_i) ⊗ H_{2m}`. -/
def trLastOut (a b : ℕ → ℕ) (m : ℕ) (X : Matrix (CombIdx a b (m + 1)) (CombIdx a b (m + 1)) ℂ) :
    Matrix (CombIdx a b m × Fin (a m)) (CombIdx a b m × Fin (a m)) ℂ :=
  Matrix.of fun x y => ∑ v : Fin (b m),
    X (Fin.snoc (α := fun j : Fin (m + 1) => Fin (a j) × Fin (b j)) x.1 (x.2, v))
      (Fin.snoc (α := fun j : Fin (m + 1) => Fin (a j) × Fin (b j)) y.1 (y.2, v))

/-- `I_{H_{2m}} ⊗ Y` for an operator `Y` on `⊗_{i<2m} H_i`, written on
`(⊗_{i<2m} H_i) ⊗ H_{2m}`. -/
def idTensorLast (a b : ℕ → ℕ) (m : ℕ) (Y : Matrix (CombIdx a b m) (CombIdx a b m) ℂ) :
    Matrix (CombIdx a b m × Fin (a m)) (CombIdx a b m × Fin (a m)) ℂ :=
  Matrix.of fun x y => (if x.2 = y.2 then 1 else 0) * Y x.1 y.1

end ChanTomoPT


