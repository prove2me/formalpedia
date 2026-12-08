-- Prove2me | Definitions.hex_82.hex_d1.Def_BipartiteQS_TwoQubit_Kronecker
-- name    : BipartiteQS_TwoQubit_Kronecker
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:22:59.38455+00:00
-- url     : https://prove2.me/theorems/82d1810d-7941-593a-9790-915f235f3d1f
-- title:
--   Young frames (alias of the shared frames), $|\lambda\cap\mu|$ and the shifted contragredient rows $c-\lambda_{d-i+1}$
-- statement:
--   - **Young frames** (p. 10): $\lambda\vdash(k,r)$ is a nonincreasing vector $\lambda\in\mathbb N^r$ with $\sum_i\lambda_i=k$ (at most $r$ nonzero rows, padded with zero rows). Rows are indexed from $0$ in Lean, so the thesis's $\lambda_1$ is `λ.row 0`; `Frame.row λ i` is $0$ beyond the last row.
--   - The Specht modules $V_\lambda$ and the **Kronecker coefficient** $g_{\mu\nu\lambda}$ (2.8), p. 36, are those of the shared definitions `BipartiteQS.Semigroup.Coefficients` (`BipartiteQS.Semigroup.kron`); `Frame` here is an alias of `BipartiteQS.Semigroup.Frame`.
--   - $|\lambda\cap\mu|$ (p. 75): the number of boxes in the intersection of the Young diagrams of $\lambda$ and $\mu$, $\sum_i\min(\lambda_i,\mu_i)$.
--   - **Shifted reversed rows**: for $c\in\mathbb N$ and $\lambda\vdash(k,r)$, the integer vector $i\mapsto c-\lambda_{r-i+1}$. With $c=\lambda_1$ it is the contragredient diagram $\lambda'_i=\lambda_1-\lambda_{d-i+1}$ (p. 76); with $c=n\lambda_1$, $m\lambda_1$ it gives (2.75)–(2.76).
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, §1.2.1, §2.3.7, pp. 10, 75–76

import Mathlib
import Definitions.hex_86.hex_cb.Def_BipartiteQS_Semigroup_Coefficients

set_option autoImplicit false

/-!
# Young frames, `|λ ∩ µ|` and shifted contragredient rows

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, §1.2.1 (p. 10: Young frames), §2.3.7 (pp. 75–76: `|λ ∩ µ|`,
contragredient diagrams, (2.75)–(2.77)).

The Specht modules and the Kronecker coefficient `g_{µνλ}` (2.8) are those of the shared module
`BipartiteQS.Semigroup.Coefficients` (`BipartiteQS.Semigroup.kron`); this module adds only what
§2.3.7 needs on top of them.

Conventions.
* A **Young frame** `λ ⊢ (k, r)` is a nonincreasing `λ : Fin r → ℕ` with `∑ᵢ λᵢ = k`
  (`Frame k r`, an alias of `BipartiteQS.Semigroup.Frame k r`): at most `r` nonzero rows, padded
  with zero rows. Rows are `0`-based, so the thesis's `λ₁` is `λ.row 0`. `Frame.row λ i` extends
  the rows by `0` beyond `r`.
* `|λ ∩ µ|` (p. 75) is the number of boxes common to the Young diagrams of `λ` and `µ`:
  `∑ᵢ min(λᵢ, µᵢ)`.
* `revShift c λ` is the integer vector `i ↦ c − λ_{r−i+1}` (1-based; `Fin.rev` 0-based). With
  `c = λ₁` it is the contragredient diagram `λ′ᵢ = λ₁ − λ_{d−i+1}` (p. 76); with `c = nλ₁`,
  `c = mλ₁` it gives (2.75)–(2.76). It is computed in `ℤ`, so no truncated subtraction occurs.
-/

namespace BipartiteQS.TwoQubit

/-- **Young frames** `λ ⊢ (k, r)` (p. 10): nonincreasing `λ : Fin r → ℕ` with `∑ᵢ λᵢ = k`; the
shared `BipartiteQS.Semigroup.Frame`, on which `BipartiteQS.Semigroup.kron` is defined. -/
abbrev Frame (k r : ℕ) := BipartiteQS.Semigroup.Frame k r

/-- The `i`-th row (`0`-based) of a frame, `0` beyond its last row. -/
def Frame.row {k r : ℕ} (fr : Frame k r) (i : ℕ) : ℕ :=
  if h : i < r then fr.1 ⟨i, h⟩ else 0

/-- `|λ ∩ µ|` (p. 75): the number of boxes in the intersection of the Young diagrams of `λ` and
`µ`, `∑ᵢ min(λᵢ, µᵢ)` (rows padded with zeros). -/
def interSize {k k' r r' : ℕ} (la : Frame k r) (mu : Frame k' r') : ℕ :=
  ∑ i ∈ Finset.range (max r r'), min (la.row i) (mu.row i)

/-- The integer vector `i ↦ c − λ_{r−i+1}` (1-based indices), i.e. `c − λ (Fin.rev i)`.
`revShift λ₁ λ` is the contragredient diagram `λ′` of p. 76; (2.75)–(2.77) are
`revShift (nλ₁) µ`, `revShift (mλ₁) ν`, `revShift λ₁ λ`. -/
def revShift {k r : ℕ} (c : ℕ) (fr : Frame k r) : Fin r → ℤ :=
  fun i => (c : ℤ) - (fr.1 i.rev : ℤ)

end BipartiteQS.TwoQubit


