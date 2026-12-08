-- Prove2me | Definitions.hex_17.hex_78.Def_TrotterError_ProductFormula
-- name    : TrotterError_ProductFormula
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:34.891677+00:00
-- url     : https://prove2.me/theorems/17780b82-96a0-597d-81c5-263359eeb3d6
-- title:
--   General product formula (15), its pth order, and the error operators T(τ), E(τ), M(t) of (32)-(34)
-- statement:
--   A product formula with $\Upsilon$ stages and $\Gamma$ summands has real coefficients $a_{(\upsilon,\gamma)}$ and permutations $\pi_\upsilon$; for operators $H_1,\dots,H_\Gamma$ it is $S(t)=\prod_{\upsilon=1}^{\Upsilon}\prod_{\gamma=1}^{\Gamma}e^{ta_{(\upsilon,\gamma)}H_{\pi_\upsilon(\gamma)}}$ with the products ordered by (6). Listing the pairs $(\upsilon,\gamma)$ in lexicographic order ($k=\Gamma\upsilon+\gamma$, 0-based), with $X_k=a_{(\upsilon,\gamma)}H_{\pi_\upsilon(\gamma)}$ and $H=\sum_\gamma H_\gamma$:
--   $$T(\tau)=\sum_k\Big(\overrightarrow{\textstyle\prod}_{k'<k}e^{-\tau X_{k'}}\Big)X_k\Big(\overleftarrow{\textstyle\prod}_{k'<k}e^{\tau X_{k'}}\Big)-\overrightarrow{\textstyle\prod}_{k'}e^{-\tau X_{k'}}\,H\,\overleftarrow{\textstyle\prod}_{k'}e^{\tau X_{k'}},$$
--   $$E(\tau)=\sum_k\Big(\overleftarrow{\textstyle\prod}_{k'>k}e^{\tau X_{k'}}\Big)X_k\Big(\overrightarrow{\textstyle\prod}_{k'>k}e^{-\tau X_{k'}}\Big)-H,\qquad M(t)=\exp_{\mathcal T}\Big(\int_0^t d\tau\,e^{-\tau H}E(\tau)e^{\tau H}\Big)-I.$$
--   $S$ is of order $p$ for $H_1,\dots,H_\Gamma$ when $S(t)-e^{tH}=O(t^{p+1})$ (order condition near $0$). `CoeffBounded` is $|a_{(\upsilon,\gamma)}|\le1$.
--
--   **Formalization Note** The bound $|a|\le1$ (p. 13) is not part of the structure; the theorems that need it assume `CoeffBounded`. Theorem 8 holds without it.
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, (15)-(16) pp. 12-13, Section 3.2 and (32)-(34) p. 17

import Definitions.hex_a9.hex_6f.Def_TrotterError_Basic

open scoped Matrix.Norms.L2Operator

namespace TrotterError

noncomputable section

/-! # General product formulas and their error operators
(*A Theory of Trotter Error*, arXiv:1912.08854v3, (15) p. 12, Section 3.2 p. 17) -/

/-- The data of a general product formula (15), p. 12, with `Υ` stages and `Γ` summands:
real coefficients `a (υ, γ)` and, for each stage `υ`, a permutation `π υ` of the summands.
Indices are `0`-based: stage `υ : Fin Υ` is the paper's `υ + 1`, summand `γ : Fin Γ` the paper's
`γ + 1`. The paper's bound `|a_(υ,γ)| ≤ 1` is imposed in the theorems that use it. -/
structure ProductFormula (Υ Γ : ℕ) where
  /-- the coefficients `a_(υ,γ)` -/
  a : Fin Υ → Fin Γ → ℝ
  /-- the permutation `π_υ` used in stage `υ` -/
  π : Fin Υ → Equiv.Perm (Fin Γ)

namespace ProductFormula

variable {Υ Γ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `H = Σ_{γ=1}^{Γ} H_γ`. -/
def Hsum (H : Fin Γ → Op ι) : Op ι := ∑ γ, H γ

/-- The product formula (15), p. 12:
`S(t) = ∏_{υ=1}^{Υ} ∏_{γ=1}^{Γ} e^{t a_(υ,γ) H_{π_υ(γ)}}`, both products ordered by
convention (6) (indices increase from right to left). -/
def S (F : ProductFormula Υ Γ) (H : Fin Γ → Op ι) (t : ℝ) : Op ι :=
  lprod (fun υ : Fin Υ => lprod (fun γ : Fin Γ => eT (t * F.a υ γ) (H (F.π υ γ))))

/-- The exponent `a_(υ,γ) H_{π_υ(γ)}` of the `k`-th factor, where the stage-summand pairs
`(υ, γ)` are listed in the lexicographic order of Section 3.2 (p. 17): `finProdFinEquiv` sends
`(υ, γ)` to `Γ υ + γ`, so `k < k'` iff `(υ, γ) ≺ (υ', γ')`. -/
def X (F : ProductFormula Υ Γ) (H : Fin Γ → Op ι) (k : Fin (Υ * Γ)) : Op ι :=
  ((F.a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 : ℝ) : ℂ) •
    H (F.π (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

/-- The list of factors `e^{τ a_(υ,γ) H_{π_υ(γ)}}` in increasing lexicographic order of `(υ, γ)`. -/
def facs (F : ProductFormula Υ Γ) (H : Fin Γ → Op ι) (τ : ℝ) : List (Op ι) :=
  List.ofFn (fun k : Fin (Υ * Γ) => eT τ (F.X H k))

/-- The additive error operator `T(τ)` of (32), p. 17:
`T(τ) = Σ_{(υ,γ)} →∏_{(υ',γ') ≺ (υ,γ)} e^{−τ a H} (a_(υ,γ) H_{π_υ(γ)}) ←∏_{(υ',γ') ≺ (υ,γ)} e^{τ a H}
 − →∏_{(υ',γ')} e^{−τ a H} H ←∏_{(υ',γ')} e^{τ a H}`.
`→∏` lists factors with increasing index from left to right, `←∏` from right to left (6). -/
def T (F : ProductFormula Υ Γ) (H : Fin Γ → Op ι) (τ : ℝ) : Op ι :=
  (∑ k : Fin (Υ * Γ),
      ((F.facs H (-τ)).take k).prod * F.X H k * ((F.facs H τ).take k).reverse.prod)
    - (F.facs H (-τ)).prod * Hsum H * (F.facs H τ).reverse.prod

/-- The exponentiated error operator `E(τ)` of (33), p. 17:
`E(τ) = Σ_{(υ,γ)} ←∏_{(υ',γ') ≻ (υ,γ)} e^{τ a H} (a_(υ,γ) H_{π_υ(γ)}) →∏_{(υ',γ') ≻ (υ,γ)} e^{−τ a H} − H`. -/
def E (F : ProductFormula Υ Γ) (H : Fin Γ → Op ι) (τ : ℝ) : Op ι :=
  (∑ k : Fin (Υ * Γ),
      ((F.facs H τ).drop (k + 1)).reverse.prod * F.X H k * ((F.facs H (-τ)).drop (k + 1)).prod)
    - Hsum H

/-- The multiplicative error operator `M(t)` of (34), p. 17:
`M(t) = exp_T(∫_0^t dτ e^{−τH} E(τ) e^{τH}) − I`. -/
def M (F : ProductFormula Υ Γ) (H : Fin Γ → Op ι) (t : ℝ) : Op ι :=
  expT (fun τ => eT (-τ) (Hsum H) * F.E H τ * eT τ (Hsum H)) t - 1

/-- `S` is a `p`th-order product formula for the summands `H` ((16), p. 13; Section 3.3, p. 18):
`S(t) = e^{tH} + O(t^{p+1})`, i.e. `‖S(t) − e^{tH}‖ ≤ c |t|^{p+1}` for `|t| ≤ t₀`, some `c, t₀ > 0`. -/
def IsOrder (F : ProductFormula Υ Γ) (p : ℕ) (H : Fin Γ → Op ι) : Prop :=
  OrderCond (fun t => F.S H t - eT t (Hsum H)) (p + 1)

/-- The coefficients are uniformly bounded by `1` in absolute value (p. 13). -/
def CoeffBounded (F : ProductFormula Υ Γ) : Prop := ∀ υ γ, |F.a υ γ| ≤ 1

end ProductFormula

end

end TrotterError


