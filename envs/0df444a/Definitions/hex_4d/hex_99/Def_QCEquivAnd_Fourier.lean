-- Prove2me | Definitions.hex_4d.hex_99.Def_QCEquivAnd_Fourier
-- name    : QCEquivAnd_Fourier
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:55.614579+00:00
-- url     : https://prove2.me/theorems/4d996462-8ff9-5b60-b5f3-738bd0d40ed8
-- title:
--   Fourier coefficients and Fourier $\ell_1$-mass above level $t$ on $\{0,1\}^\iota$
-- statement:
--   For $S\subseteq\iota$ let $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}=\prod_{i\in S}(1-2x_i)$ on $\{0,1\}^\iota$. Every $h:\{0,1\}^\iota\to\mathbb R$ has the Fourier expansion $h=\sum_S\hat h(S)\chi_S$ with
--   $$\hat h(S)=\mathbb E_{x}\bigl[h(x)\chi_S(x)\bigr]\qquad(x\text{ uniform on }\{0,1\}^\iota).$$
--   The **Fourier $\ell_1$-mass above level $t$** is
--   $$\|\hat h\|_1^{\ge t}=\sum_{S\subseteq\iota,\ |S|\ge t}|\hat h(S)|.$$
--
--   Claim 4.2 bounds this mass for restricted and averaged functions; it is the analytic half of the proof of Theorem 1.3.
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 8, Definition 2.4

import Mathlib
import Definitions.hex_28.hex_09.Def_QCEquivAnd_Poly

/-!
# Fourier coefficients and Fourier ℓ1-mass above a level on `{0,1}^ι`

arXiv:2606.03249v1, Definition 2.4, p. 8.
-/

noncomputable section

open Finset

namespace QCEquivAnd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The character `χ_S(x) = (-1)^{Σ_{i∈S} x_i} = Π_{i∈S} (1 - 2x_i)` on `{0,1}^ι`. -/
def chi (S : Finset ι) (x : Cube ι) : ℝ := ∏ i ∈ S, (if x i then (-1 : ℝ) else 1)

/-- The Fourier coefficient `ĥ(S) = 𝔼_x[h(x) χ_S(x)]` (uniform `x ∈ {0,1}^ι`), so that
`h = Σ_S ĥ(S) χ_S`. -/
def fourierCoeff (h : Cube ι → ℝ) (S : Finset ι) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : Cube ι, h x * chi S x

open Classical in
/-- The Fourier ℓ1-mass above level `t`: `‖ĥ‖₁^{≥t} = Σ_{|S| ≥ t} |ĥ(S)|` (Definition 2.4). -/
def l1MassAbove (h : Cube ι → ℝ) (t : ℕ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset ι => t ≤ S.card), |fourierCoeff h S|

end QCEquivAnd


