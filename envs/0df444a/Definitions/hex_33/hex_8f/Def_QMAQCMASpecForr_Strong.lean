-- Prove2me | Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong
-- name    : QMAQCMASpecForr_Strong
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:33.353487+00:00
-- url     : https://prove2.me/theorems/338f2d18-4177-5389-a009-d943097580ae
-- title:
--   $\gamma^{(S)}_y$, the distribution $\mathsf{Strong}_\kappa$ (with $y=0^n$ included), good multisets and the matrices $M^{S,U}$, $M^S$, $A^S$, $B^S$
-- statement:
--   - $\gamma^{(S)}_y=\big(\ell^{-1/2}\sum_{i\in[\ell]}(-1)^{y\cdot s_i}\big)^2$ (eq. (28)).
--   - $\mathsf{Strong}_\kappa$ (Definition 7.2): $s_1,\dots,s_\ell$ i.i.d. uniform on $\{0,1\}^n$; given $S$, each $y\in\{0,1\}^n$ enters $U$ independently with probability $1-\tfrac12 e^{-\kappa\gamma^{(S)}_y}$. Probabilities are the finite sums of the explicit weights: `strongProb`, `uProb` (over $U$ given $S$) and `sProb` (over $S$).
--   - $S$ is **good** if for $k=1,2,3$ the only identities $s_{i_1}\oplus\cdots\oplus s_{i_{2k}}=0^n$ are the trivial ones (every index with even multiplicity).
--   - $M^{S,U}$ is the principal submatrix on $S$ of $H^{\otimes n}\Pi_U H^{\otimes n}$ (p. 33); $M^S$ the same for $H^{\otimes n}\,\mathbb E_U[\Pi_U]\,H^{\otimes n}=H^{\otimes n}\mathrm{Diag}[(1-\tfrac12e^{-\kappa\gamma_y})_y]H^{\otimes n}$, whose principal submatrices are the $M^S_{[\Delta]}$ of Claim 7.8; $A^S$ and $B^S$ are (34a)-(34b).
--
--   **Formalization Note** Definition 7.2(b) adds only $y\ne0^n$ to $U$. The point $y=0^n$ is included here with probability $1-\tfrac12e^{-\kappa\ell}$ ($\gamma_0=\ell$): the remark after Definition 7.2 assigns $0^n$ the probability "$1-e^{\kappa\ell}/2$" (sign typo), the proof of Claim 7.8 uses $\mathbb E_U[\Pi_U]=\mathrm{Diag}[(1-\frac12e^{-\kappa\gamma_y})_y]$ over all $y$ (p. 35), and the purification (86) ranges over all $y$ (p. 52). Every theorem using $\mathsf{Strong}$ declares this correction.
-- source:
--   arXiv:2511.09551v2, Definition 7.2 and eq. (28), p. 32; proof of Lemma 7.3, pp. 33-35

import Mathlib
import Definitions.hex_ef.hex_3b.Def_QMAQCMASpecForr_Basic

set_option autoImplicit false

/-!
The `Strong_κ` distribution and the objects of Section 7 of Bostanci, Haferkamp, Nirkhe, Zhandry,
*Separating QMA from QCMA with a classical oracle* (arXiv:2511.09551v2, pp. 32–37): `γ^{(S)}_y`
(eq. (28)), `Strong_κ` (Definition 7.2, with the point `y = 0^n` included, see below), "good"
multisets (proof of Lemma 7.3), and the matrices `M^{S,U}`, `M^S`, `A^S`, `B^S` (pp. 33–34).

Multisets `S = {s₁, …, s_ℓ}` are `ℓ`-tuples `s : Fin ℓ → {0,1}^n` (the paper samples each `s_i`
independently and uniformly). Probabilities over `Strong_κ` are finite sums of the explicit
probability weights.
-/

namespace QMAQCMASpecForr

open scoped BigOperators
open Matrix Classical

/-- `γ^{(S)}_y = (ℓ^{-1/2} ∑_{i ∈ [ℓ]} (-1)^{y·s_i})²` (eq. (28), p. 32). -/
noncomputable def gammaS {n ℓ : ℕ} (s : Fin ℓ → Cube n) (y : Cube n) : ℝ :=
  (1 / (ℓ : ℝ)) * (∑ i, (if dotC y (s i) then (-1 : ℝ) else 1)) ^ 2

/-- The probability `ℙ[y ∈ U] = 1 − ½ e^{−κ γ^{(S)}_y}` with which `Strong_κ` puts `y` into `U`
given `S` (Definition 7.2(b), p. 32; the page image shows `1 − ½e^{−κγ}`). -/
noncomputable def pIn {n ℓ : ℕ} (κ : ℝ) (s : Fin ℓ → Cube n) (y : Cube n) : ℝ :=
  1 - (1 / 2) * Real.exp (-κ * gammaS s y)

/-- The conditional probability of the set `U` given the multiset `S` under `Strong_κ`: each
`y ∈ {0,1}^n` (including `y = 0^n`, which then has probability `1 − ½e^{−κℓ}`, as in the remark
after Definition 7.2 and as the proofs of Claim 7.8 and Lemma 11.2 require) is put into `U`
independently with probability `pIn κ s y`. -/
noncomputable def uWeight {n ℓ : ℕ} (κ : ℝ) (s : Fin ℓ → Cube n) (U : Finset (Cube n)) : ℝ :=
  ∏ y, if y ∈ U then pIn κ s y else 1 - pIn κ s y

/-- The probability of the pair `(S, U)` (`S` given as the tuple `s`) under `Strong_κ`
(Definition 7.2): each `s_i` uniform on `{0,1}^n`, then `U` given `S` as in `uWeight`. -/
noncomputable def strongWeight {n ℓ : ℕ} (κ : ℝ) (s : Fin ℓ → Cube n) (U : Finset (Cube n)) :
    ℝ :=
  (1 / (2 : ℝ) ^ (n * ℓ)) * uWeight κ s U

/-- `ℙ_{(S,U) ∼ Strong_κ}[E(S, U)]`. -/
noncomputable def strongProb {n ℓ : ℕ} (κ : ℝ)
    (E : (Fin ℓ → Cube n) → Finset (Cube n) → Prop) : ℝ :=
  ∑ s : Fin ℓ → Cube n, ∑ U : Finset (Cube n), if E s U then strongWeight κ s U else 0

/-- `ℙ_U[E(U)]` over the choice of `U` given the multiset `S` (as in Claims 7.6, 7.7). -/
noncomputable def uProb {n ℓ : ℕ} (κ : ℝ) (s : Fin ℓ → Cube n)
    (E : Finset (Cube n) → Prop) : ℝ :=
  ∑ U : Finset (Cube n), if E U then uWeight κ s U else 0

/-- `ℙ_S[E(S)]` over a uniformly random multiset `S = {s₁, …, s_ℓ}` (each `s_i` uniform). -/
noncomputable def sProb {n ℓ : ℕ} (E : (Fin ℓ → Cube n) → Prop) : ℝ :=
  (1 / (2 : ℝ) ^ (n * ℓ)) * ((Finset.univ.filter fun s : Fin ℓ → Cube n => E s).card : ℝ)

/-- The XOR `s_{i₁} ⊕ ⋯ ⊕ s_{i_m}` of the entries selected by an index tuple. -/
def xorSum {n ℓ m : ℕ} (s : Fin ℓ → Cube n) (idx : Fin m → Fin ℓ) : Cube n :=
  fun b => decide (Odd ((Finset.univ.filter fun j => s (idx j) b = true).card))

/-- An index tuple `(i₁, …, i_m)` is **trivial** if every index occurs with even multiplicity
(proof of Lemma 7.3, p. 33). -/
def TrivialIdx {ℓ m : ℕ} (idx : Fin m → Fin ℓ) : Prop :=
  ∀ i : Fin ℓ, Even ((Finset.univ.filter fun j => idx j = i).card)

/-- `S = {s₁, …, s_ℓ}` is **good** (proof of Lemma 7.3, p. 33): for `k = 1, 2, 3` the only
identities `s_{i₁} ⊕ ⋯ ⊕ s_{i_{2k}} = 0^n` that hold are the trivial ones. -/
def IsGood {n ℓ : ℕ} (s : Fin ℓ → Cube n) : Prop :=
  ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ idx : Fin (2 * k) → Fin ℓ,
    xorSum s idx = zeroC n → TrivialIdx idx

/-- `H^{⊗n} · Π_U · H^{⊗n}`; its principal submatrix on `S` is `M^{S,U}` (p. 33: "we think of
`M^{S,U}` as the sub-matrix of `H^{⊗n} · Π_U · H^{⊗n}`"). -/
noncomputable def HUH {n : ℕ} (U : Finset (Cube n)) : Matrix (Cube n) (Cube n) ℂ :=
  hadamard n * proj U * hadamard n

/-- `M^{S,U} = Π_S · H^{⊗n} · Π_U · H^{⊗n} · Π_S`, viewed as the principal submatrix of
`H^{⊗n} Π_U H^{⊗n}` on the (distinct elements of) `S` (p. 33). -/
noncomputable def MSU {n ℓ : ℕ} (s : Fin ℓ → Cube n) (U : Finset (Cube n)) :
    Matrix (elems s) (elems s) ℂ :=
  principal (HUH U) (elems s)

/-- `H^{⊗n} · 𝔼_U[Π_U] · H^{⊗n} = H^{⊗n} · Diag[(1 − ½e^{−κγ^{(S)}_y})_y] · H^{⊗n}` (proof of
Claim 7.8, p. 35); its principal submatrices are the `M^S_[Δ]` of Claim 7.8 (`Δ ⊆ {0,1}^n`). -/
noncomputable def MSfull {n ℓ : ℕ} (κ : ℝ) (s : Fin ℓ → Cube n) : Matrix (Cube n) (Cube n) ℂ :=
  hadamard n * Matrix.diagonal (fun y => (pIn κ s y : ℂ)) * hadamard n

/-- `M^S = 𝔼_U[M^{S,U}]` (p. 34), the principal submatrix of `MSfull` on `S`. -/
noncomputable def MS {n ℓ : ℕ} (κ : ℝ) (s : Fin ℓ → Cube n) : Matrix (elems s) (elems s) ℂ :=
  principal (MSfull κ s) (elems s)

/-- `A^S = H^{⊗n} · Diag[(½ + (κ/2)γ^{(S)}_y − (κ²/4)(γ^{(S)}_y)²)_y] · H^{⊗n}` (eq. (34a)). -/
noncomputable def AS {n ℓ : ℕ} (κ : ℝ) (s : Fin ℓ → Cube n) : Matrix (Cube n) (Cube n) ℂ :=
  hadamard n * Matrix.diagonal (fun y =>
    ((1 / 2 + κ / 2 * gammaS s y - κ ^ 2 / 4 * gammaS s y ^ 2 : ℝ) : ℂ)) * hadamard n

/-- `B^S = H^{⊗n} · Diag[(½ + (κ/2)γ^{(S)}_y)_y] · H^{⊗n}` (eq. (34b)). -/
noncomputable def BS {n ℓ : ℕ} (κ : ℝ) (s : Fin ℓ → Cube n) : Matrix (Cube n) (Cube n) ℂ :=
  hadamard n * Matrix.diagonal (fun y => ((1 / 2 + κ / 2 * gammaS s y : ℝ) : ℂ)) * hadamard n

end QMAQCMASpecForr


