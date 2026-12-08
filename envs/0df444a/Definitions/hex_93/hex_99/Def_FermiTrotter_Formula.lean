-- Prove2me | Definitions.hex_93.hex_99.Def_FermiTrotter_Formula
-- name    : FermiTrotter_Formula
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:33:58.415493+00:00
-- url     : https://prove2.me/theorems/9399f287-91f3-5ce0-8079-f70b9512daff
-- title:
--   Two-term product formulas $S(t)=\prod_\upsilon e^{-ita_\upsilon T}e^{-itb_\upsilon V}$, their order, ordered products of evolutions and the double time integral
-- statement:
--   * $e^{-isX}$ is the matrix exponential.
--   * A **two-term product formula** has $\Upsilon$ stages with real coefficients and is $S(t)=\prod_{\upsilon=1}^{\Upsilon}e^{-ita_\upsilon T}e^{-itb_\upsilon V}$, an ordered product with $\upsilon=1$ leftmost (so $e^{-itb_\Upsilon V}$ acts first). $S_1(t)=e^{-itT}e^{-itV}$ (Eq. (17)) and the Suzuki formulas (18) are of this form, after inserting zero coefficients where needed.
--   * $S$ is a **$p$th-order formula** for $H=T+V$ if $\|S(t)-e^{-itH}\|=O(t^{p+1})$ as $t\to0$ (spectral norm).
--   * An ordered product of evolutions with time variables $\tau_1,\tau_2$ is a product of factors $e^{-i(\alpha\tau_1+\beta\tau_2)H_g}$, with $H_0=V$ and $H_1=T$.
--   * $\int_0^t d\tau_1\int_0^{\tau_1}d\tau_2\,G(\tau_1,\tau_2)$ of a matrix-valued function is taken entry by entry.
--
--   **Formalization Note** The order is the local order for the given $T$, $V$, as in the commutator theory of Trotter error that Proposition 1 cites. The order condition is stated on the real function $t\mapsto\|S(t)-e^{-itH}\|$, because Mathlib gives matrices no global norm.
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, p. 9 (Eqs. (17)–(18)), p. 10 (Proposition 1, Eqs. (21)–(22))

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder

noncomputable section

namespace FermiTrotter

/-!
# Two-term product formulas, their order, and the double time integral

Su, Huang, Campbell, *Nearly tight Trotterization of interacting electrons*, arXiv:2012.09194v2,
Section 2.1 (p. 9: Eqs. (17)–(18)) and Proposition 1 (p. 10: Eqs. (21)–(22)).

* `evol X s = e^{−isX}` (matrix exponential).
* A two-term product formula is `S(t) = ∏_{υ=1}^{Υ} e^{−it a_υ T} e^{−it b_υ V}` with real
  coefficients `a_υ`, `b_υ`; the factor `υ = 1` is leftmost, so the rightmost factor
  `e^{−it b_Υ V}` acts first. The Lie–Trotter formula `S_1(t) = e^{−itT}e^{−itV}` of (17) is
  `Υ = 1`, `a = b = (1)`; the Suzuki formula `S_2(t) = e^{−i(t/2)V}e^{−itT}e^{−i(t/2)V}` is
  `Υ = 2`, `a = (0, 1)`, `b = (1/2, 1/2)`; every `S_{2k}` of (18), being a product of exponentials
  of `T` and `V`, is of this form after inserting zero coefficients.
* `HasOrder p F T V`: `F` is a `p`th-order formula for `H = T + V`, i.e.
  `‖S(t) − e^{−itH}‖ = O(t^{p+1})` as `t → 0` (spectral norm).
* `iint t G = ∫_0^t dτ₁ ∫_0^{τ₁} dτ₂ G(τ₁, τ₂)`, entrywise.

**Formalization Note.** Matrices are not given a global norm in Mathlib, so the order condition
is stated on the real function `t ↦ ‖S(t) − e^{−itH}‖` (spectral norm) and the matrix-valued double
integral is taken entry by entry (interval integrals of the entries). The order is the local
order for the given `T`, `V` (as in the cited commutator-scaling theory); a formula of order `p`
for all `T`, `V` is in particular of order `p` for each of them.
-/

/-- The evolution `e^{−isX}` (matrix exponential). -/
def evol {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-((s : ℂ) * Complex.I)) • X)

/-- A two-term product formula: `Υ` stages with real coefficients `a_υ` (on `T`) and `b_υ`
(on `V`). -/
structure TwoTermFormula where
  /-- The number `Υ` of stages. -/
  stages : ℕ
  /-- The coefficients `a_υ` of `T`. -/
  a : Fin stages → ℝ
  /-- The coefficients `b_υ` of `V`. -/
  b : Fin stages → ℝ

/-- The product formula `S(t) = ∏_{υ=1}^{Υ} e^{−it a_υ T} e^{−it b_υ V}`, an ordered product with
`υ = 1` leftmost. -/
def TwoTermFormula.eval (F : TwoTermFormula) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T V : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (List.ofFn fun υ : Fin F.stages => evol T (t * F.a υ) * evol V (t * F.b υ)).prod

/-- `F` is a `p`th-order formula for `H = T + V`: `‖S(t) − e^{−itH}‖ = O(t^{p+1})` as `t → 0`. -/
def HasOrder (p : ℕ) (F : TwoTermFormula) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T V : Matrix ι ι ℂ) : Prop :=
  (fun t : ℝ => opNorm (F.eval T V t - evol (T + V) t)) =O[nhds 0] (fun t : ℝ => t ^ (p + 1))

/-- The double integral `∫_0^t dτ₁ ∫_0^{τ₁} dτ₂ G(τ₁, τ₂)` of a matrix-valued function, entrywise. -/
def iint {ι : Type} (t : ℝ) (G : ℝ → ℝ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun r c => ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, G τ₁ τ₂ r c

/-- An ordered product of evolutions of `T` and `V` with time variables `τ₁`, `τ₂`: each entry
`(g, α, β)` of the list contributes `e^{−i(ατ₁ + βτ₂)H_g}` with `H_0 = V`, `H_1 = T` (the first
entry is leftmost). -/
def evolProd {ι : Type} [Fintype ι] [DecidableEq ι] (T V : Matrix ι ι ℂ)
    (L : List (Fin 2 × ℝ × ℝ)) (τ₁ τ₂ : ℝ) : Matrix ι ι ℂ :=
  (L.map fun e => evol (if e.1 = 0 then V else T) (e.2.1 * τ₁ + e.2.2 * τ₂)).prod

end FermiTrotter


