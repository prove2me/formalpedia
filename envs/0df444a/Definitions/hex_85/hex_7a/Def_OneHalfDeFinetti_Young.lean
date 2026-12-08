-- Prove2me | Definitions.hex_85.hex_7a.Def_OneHalfDeFinetti_Young
-- name    : OneHalfDeFinetti_Young
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:13.953624+00:00
-- url     : https://prove2.me/theorems/857ae561-5a96-51d0-a1e2-6c81750c31e6
-- title:
--   Young diagrams $\mathrm{Par}(k,d)$, tableaux, $\dim V_\mu$, $\dim U^d_\mu$, Schur and shifted Schur functions, Littlewood–Richardson coefficients, $\lambda_\ell$, $\mathrm{Spec}_d$, $x_q$
-- statement:
--   A Young diagram with at most $d$ rows is its padded row-length vector $\lambda=(\lambda_1,\dots,\lambda_d)$, weakly decreasing; box $(i,j)$ (row $i$, column $j$, from $0$) lies in $\lambda$ iff $j<\lambda_i$; its content is $c(i,j)=j-i$.
--
--   - $\mathrm{Par}(k,d)$: diagrams with $k$ boxes and at most $d$ rows (p. 6).
--   - Semistandard tableaux: entries in $\{1..d\}$, weakly increasing along rows, strictly down columns; **reverse tableaux**: weakly decreasing along rows, strictly decreasing down columns (p. 7); standard tableaux: bijective fillings with $\{1..|\mu|\}$ increasing along rows and columns.
--   - $\dim V_\mu$ = number of standard tableaux of shape $\mu$; $\dim U^d_\mu$ = number of semistandard tableaux of shape $\mu$ with entries $\le d$.
--   - Schur function (16): $s_\mu(r)=\sum_T\prod_{\alpha\in\mu}r_{T(\alpha)}$ over semistandard $T$.
--   - Shifted Schur function (17): $s^\star_\mu(x)=\sum_T\prod_{\alpha\in\mu}(x_{T(\alpha)}-c(\alpha))$ over **reverse** tableaux $T$.
--   - $c^\lambda_{\mu\nu}$: if $\mu\subseteq\lambda$, the number of Littlewood–Richardson tableaux of shape $\lambda/\mu$ and content $\nu$ (semistandard skew fillings whose reading word, rows top to bottom and each right to left, is a lattice word); otherwise $0$.
--   - $\lambda_\ell$ = smallest non-zero row of $\lambda$ ($0$ for the empty diagram, a value never used).
--   - $(m^d)$ = $d$ rows of length $m$; $\mathrm{Spec}_d=\{r\ge0,\ \sum r_i=1\}$; $x_q$ = first $q$ coordinates $1/q$, the rest $0$.
--
--   **Formalization Note** The paper defines $\dim V_\mu$, $\dim U^d_\mu$ and $c^\lambda_{\mu\nu}$ representation-theoretically (dimension of the $S_k$-irrep, of the $U(d)$-irrep, multiplicity of $U^d_\lambda$ in $U^d_\mu\otimes U^d_\nu$); the classical counts used here (Young–Frobenius, the paper's own p. 10 remark, the Littlewood–Richardson rule, Fulton *Young Tableaux* §5.2) are equal to them for diagrams with at most $d$ rows. Checked by evaluation: $|\mathrm{Par}(4,3)|=4$, $\dim V_{(2,1)}=2$, $\dim U^3_{(2,1)}=8$, $c^{(3,2,1)}_{(2,1),(2,1)}=2$, $c^{(2)}_{(1,1),(1)}=0$.
-- source:
--   arXiv:quant-ph/0602130v4, §III.A p. 6, §III.B p. 7 (Eqs. (16), (17)), Lemma III.3 p. 8, Theorem III.7 p. 9, Corollary III.9 p. 10, §IV p. 11

import Mathlib

set_option autoImplicit false

/-!
# Young diagrams, tableaux, Schur and shifted Schur functions, Littlewood–Richardson coefficients

Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*,
arXiv:quant-ph/0602130v4, §III.A (p. 6: `Par(k, d)`, `dim V_λ`, `dim U^d_λ`), §III.B (p. 7: the Schur function (16),
reverse tableaux, the shifted Schur function (17)), Lemma III.3 (p. 8: Littlewood–Richardson coefficients),
Theorem III.7 (p. 9: `λ_ℓ`), Corollary III.9 (p. 10: `(m^d)`), §IV (p. 11: `Spec_d`, the vertices `x_q` of `Δ(d)`).

A Young diagram with at most `d` rows is its row-length vector `λ : Fin d → ℕ`, weakly decreasing and padded with
zeros, exactly as the paper evaluates `λ = (λ₁, …, λ_d)`. Rows and columns are numbered from `0`; the box `(i, j)`
(row `i`, column `j`) belongs to `λ` iff `j < λ i`.
-/

noncomputable section

namespace OneHalfDeFinetti

/-- `Par(k, d)`: the Young diagrams with `k` boxes and at most `d` rows (p. 6), as weakly decreasing row-length
vectors `λ : Fin d → ℕ` with `∑ λᵢ = k`. -/
def Par (k d : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
    (fun la => (∀ i j : Fin d, i ≤ j → la j ≤ la i) ∧ ∑ i, la i = k)

/-- The boxes `(i, j)` of the diagram `λ` (row `i`, column `j`, `j < λ i`). -/
def cells {d : ℕ} (la : Fin d → ℕ) : Finset (Fin d × ℕ) :=
  (Finset.univ ×ˢ Finset.range (∑ i, la i)).filter (fun c => c.2 < la c.1)

/-- The content `c(α) = j − i` of the box `α = (i, j)` (p. 7; with 0-based indices the difference is the same). -/
def content {d : ℕ} (c : Fin d × ℕ) : ℝ :=
  (c.2 : ℝ) - ((c.1 : ℕ) : ℝ)

/-- Semistandard tableaux of shape `µ` with entries in `{1, …, d}` (here `Fin d`): entries weakly increasing to the
right along each row and strictly increasing down each column (p. 7). -/
def ssyt (d : ℕ) (mu : Fin d → ℕ) : Finset ((cells mu) → Fin d) :=
  Finset.univ.filter fun T =>
    (∀ a b : cells mu, a.1.1 = b.1.1 → a.1.2 < b.1.2 → T a ≤ T b) ∧
    (∀ a b : cells mu, a.1.2 = b.1.2 → a.1.1 < b.1.1 → T a < T b)

/-- Reverse tableaux of shape `µ` with entries in `{1, …, d}`: entries weakly decreasing to the right along each row
and strictly decreasing down each column (p. 7). -/
def reverseTableaux (d : ℕ) (mu : Fin d → ℕ) : Finset ((cells mu) → Fin d) :=
  Finset.univ.filter fun T =>
    (∀ a b : cells mu, a.1.1 = b.1.1 → a.1.2 < b.1.2 → T b ≤ T a) ∧
    (∀ a b : cells mu, a.1.2 = b.1.2 → a.1.1 < b.1.1 → T b < T a)

/-- Standard Young tableaux of shape `µ`: bijective fillings with `{1, …, |µ|}` (here `Fin |µ|`) strictly increasing
along rows and down columns. -/
def syt {d : ℕ} (mu : Fin d → ℕ) : Finset ((cells mu) → Fin (∑ i, mu i)) :=
  Finset.univ.filter fun T => Function.Bijective T ∧
    (∀ a b : cells mu, a.1.1 = b.1.1 → a.1.2 < b.1.2 → T a < T b) ∧
    (∀ a b : cells mu, a.1.2 = b.1.2 → a.1.1 < b.1.1 → T a < T b)

/-- `dim V_µ`, the dimension of the irreducible representation of `S_k` labelled by `µ` (p. 6), as the number of
standard Young tableaux of shape `µ`.

**Formalization Note** The equality of the dimension of the Specht module with the number of standard tableaux is the
classical theorem of Young–Frobenius; the number is used as the definition. -/
def dimV {d : ℕ} (mu : Fin d → ℕ) : ℕ :=
  (syt mu).card

/-- `dim U^d_µ`, the dimension of the irreducible representation of `U(d)` with highest weight `µ` (p. 6), as the
number of semistandard tableaux of shape `µ` with entries in `{1, …, d}` (the paper's own description, p. 10:
"`dim U^k_µ` is equal to the number of semi-standard tableaux T of shape µ"). -/
def dimU (d : ℕ) (mu : Fin d → ℕ) : ℕ :=
  (ssyt d mu).card

/-- The Schur function (16), p. 7: `s_µ(r₁, …, r_d) = ∑_T ∏_{α ∈ µ} r_{T(α)}`, the sum over semistandard tableaux `T`
of shape `µ` with entries in `{1, …, d}`. -/
def schur (d : ℕ) (mu : Fin d → ℕ) (r : Fin d → ℝ) : ℝ :=
  ∑ T ∈ ssyt d mu, ∏ a : cells mu, r (T a)

/-- The shifted Schur function (17), p. 7 ([1, Theorem 11.1]): `s⋆_µ(x₁, …, x_d) = ∑_T ∏_{α ∈ µ} (x_{T(α)} − c(α))`,
the sum over reverse tableaux `T` of shape `µ` with entries in `{1, …, d}`, `c(α) = j − i` the content. -/
def shiftedSchur (d : ℕ) (mu : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ T ∈ reverseTableaux d mu, ∏ a : cells mu, (x (T a) - content a.1)

/-- The boxes of the skew diagram `λ/µ`. -/
def skewCells {d : ℕ} (la mu : Fin d → ℕ) : Finset (Fin d × ℕ) :=
  (cells la).filter (fun c => c ∉ cells mu)

/-- The reading order on boxes used by the Littlewood–Richardson rule: rows from top to bottom, each row from right
to left. `readLE a b` means that `a` is read no later than `b`. -/
def readLE {d : ℕ} (a b : Fin d × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)

instance {d : ℕ} (a b : Fin d × ℕ) : Decidable (readLE a b) := by
  unfold readLE; infer_instance

/-- Littlewood–Richardson tableaux of shape `λ/µ` and content `ν`: fillings of the skew diagram `λ/µ` with entries in
`{1, …, d}`, weakly increasing along rows, strictly increasing down columns, with `νᵢ` entries equal to `i`, whose
reading word (rows top to bottom, each right to left) is a lattice word: in every initial segment each value `i`
occurs at least as often as `i + 1`. -/
def lrTableaux (d : ℕ) (la mu nu : Fin d → ℕ) : Finset ((skewCells la mu) → Fin d) :=
  Finset.univ.filter fun T =>
    (∀ a b : skewCells la mu, a.1.1 = b.1.1 → a.1.2 < b.1.2 → T a ≤ T b) ∧
    (∀ a b : skewCells la mu, a.1.2 = b.1.2 → a.1.1 < b.1.1 → T a < T b) ∧
    (∀ i : Fin d, (Finset.univ.filter fun a => T a = i).card = nu i) ∧
    (∀ (b : skewCells la mu) (i j : Fin d), (j : ℕ) = (i : ℕ) + 1 →
      (Finset.univ.filter fun a : skewCells la mu => readLE a.1 b.1 ∧ T a = j).card ≤
        (Finset.univ.filter fun a : skewCells la mu => readLE a.1 b.1 ∧ T a = i).card)

/-- The Littlewood–Richardson coefficient `c^λ_{µν}` (p. 2 and (19), p. 8: the multiplicity of `U^d_λ` in
`U^d_µ ⊗ U^d_ν`), by the Littlewood–Richardson rule: the number of Littlewood–Richardson tableaux of shape `λ/µ` and
content `ν` when `µ ⊆ λ`, and `0` otherwise (the paper uses this vanishing in the proof of Lemma III.6, p. 8).

**Formalization Note** For diagrams with at most `d` rows the Littlewood–Richardson rule (Fulton, *Young Tableaux*,
§5.2) identifies this count with the multiplicity of `U^d_λ` in `U^d_µ ⊗ U^d_ν`, i.e. with the coefficient of `s_λ`
in `s_µ s_ν` in `d` variables. -/
def lrCoeff (d : ℕ) (la mu nu : Fin d → ℕ) : ℕ :=
  if (∀ i, mu i ≤ la i) then (lrTableaux d la mu nu).card else 0

/-- `λ_ℓ`, the smallest non-zero row of `λ` (Theorem III.7, p. 9).

**Formalization Note** `sInf` on `ℕ`; the value `0` on the empty diagram is never used: Theorem III.7 assumes `n ≥ 1`,
so `λ ∈ Par(n, d)` has a non-zero row. -/
def lamMin {d : ℕ} (la : Fin d → ℕ) : ℕ :=
  sInf {x : ℕ | ∃ i, la i = x ∧ x ≠ 0}

/-- The rectangular diagram `(m^d)` with `d` rows of length `m` (Corollary III.9, p. 10). -/
def rect (m d : ℕ) : Fin d → ℕ :=
  fun _ => m

/-- `Spec_d`, the possible spectra of states on `ℂ^d` (p. 6): non-negative vectors summing to one (in any order; the
twirled product state does not depend on the order, p. 11). -/
def Spec (d : ℕ) : Set (Fin d → ℝ) :=
  {r | (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1}

/-- The vertex `x_q ∈ Spec_d` of `Δ(d)` (p. 11): first `q` coordinates `1/q`, the others `0` (`1 ≤ q ≤ d`). -/
def vertexX (d q : ℕ) : Fin d → ℝ :=
  fun i => if (i : ℕ) < q then 1 / (q : ℝ) else 0

end OneHalfDeFinetti


