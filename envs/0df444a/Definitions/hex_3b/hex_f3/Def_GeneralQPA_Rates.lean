-- Prove2me | Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
-- name    : GeneralQPA_Rates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:48.300493+00:00
-- url     : https://prove2.me/theorems/3bf3b4a4-020e-5db4-96a6-a5603f7da436
-- title:
--   Asymptotic setting, extensive products, the intensive numerator $I_n(t)$ and its rate $\Phi$
-- statement:
--   The asymptotic analysis assumes a nondegenerate sorted spectrum $p_1>\dots>p_d\ge0$ and $0<\epsilon<\min_{i<j}D_{i,j}$ (Eq. (35)). This module defines that setting, the increasing and decreasing **extensive products** of Lemma S4.13,
--
--   $$P^+_n(t)=\prod_{r=1}^m\Big(1-\frac t{n\delta+r+c}\Big),\qquad P^-_n(t)=\prod_{r=1}^m\Big(1-\frac t{n\delta-r+c}\Big),$$
--
--   cut off to $0$ beyond $A^\pm_n$, the **intensive numerator** $I_n(t)$ of Eq. (S194) (a multinomial coefficient times ratios of rising factorials of the edge variables $t_{\ell,d}$ and shifted gaps), and its exponential rate $\Phi=g(R^\infty)-g(R^\infty_k)+\sum_{\ell>k}(g(\delta^\infty_{k,\ell})-g(\delta^\infty_{k,\ell}+R^\infty_\ell))$ with $g(x)=x\ln x$ (Eq. (S195)).
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Eq. (35) (p. 6), Section S1 A (PDF 19), Eqs. (S145)–(S146), (S194)–(S195) (PDF 42–48)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

/-!
# Asymptotic setting, extensive products, the intensive numerator and its exponential rate

Li, Theil, Harrow, Chuang, arXiv:2605.21570v2: Eq. (35) (p. 6) and Section S1 A (PDF 19);
Lemma S4.13, Eqs. (S145)–(S146) (PDF 42); Lemma S4.22, Eqs. (S194)–(S195) (PDF 48);
Corollary S4.23, Eq. (S205) (PDF 49).

Indices are 0-based as in `Def_GeneralQPA_Diagrams`.
-/

noncomputable section

namespace GeneralQPA

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- The asymptotic analysis (Sections S4, S6 A; Eq. (35)) assumes a nondegenerate sorted
spectrum `p_1 > ⋯ > p_d ≥ 0`. -/
def IsNondegSpectrum {d : ℕ} (p : Fin d → ℝ) : Prop := IsSortedSpectrum p ∧ StrictAnti p

/-- Eq. (35): `0 < ϵ < min_{i<j} D_{i,j}` (so `p` lies in the interior of `R_ϵ`). -/
def IsAdmissibleEps {d : ℕ} (p : Fin d → ℝ) (ϵ : ℝ) : Prop :=
  0 < ϵ ∧ ∀ i j : Fin d, i < j → ϵ < p i - p j

/-- Eq. (S145), increasing case, with `a = nδ ∈ ℤ`: `P^+_n(t) = Π_{r=1}^{m}(1 − t/(nδ + r + c))`
for `0 ≤ t < A^+_n = nδ + c + 1`, and `0` for `t ≥ A^+_n`. -/
def extProdPlus (a c : ℤ) (m t : ℕ) : ℝ :=
  if (t : ℤ) < a + c + 1 then ∏ r ∈ Finset.Icc 1 m, (1 - (t : ℝ) / ((a : ℝ) + r + c)) else 0

/-- Eq. (S145), decreasing case, with `a = nδ ∈ ℤ`: `P^-_n(t) = Π_{r=1}^{m}(1 − t/(nδ − r + c))`
for `0 ≤ t < A^-_n = n(δ − R) + c = a − m + c`, and `0` for `t ≥ A^-_n`. -/
def extProdMinus (a c : ℤ) (m t : ℕ) : ℝ :=
  if (t : ℤ) < a - m + c then ∏ r ∈ Finset.Icc 1 m, (1 - (t : ℝ) / ((a : ℝ) - r + c)) else 0

/-- Eq. (S194): the intensive numerator
`I_n(t) = binom(m; m) Π_{ℓ<k} (−t_{ℓ,d})^{\overline{m_ℓ}} / (∆̃_{k,ℓ}+1)^{\overline{m_ℓ}}
  Π_{ℓ>k} (t_{ℓ−1,d}+1)^{\overline{m_ℓ}} / (∆̃_{k,ℓ}+1)^{\overline{m_ℓ}}`,
where `tt i` is the edge variable `t_{i,d}` of the (0-based) row `i`. -/
def intensiveNumerator {d : ℕ} (ς : YD d) (k : Fin d) (mv : Fin d → ℕ) (tt : ℕ → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ mv : ℝ) *
    (∏ ℓ ∈ Finset.univ.filter (· < k),
      rising (-(tt ℓ.val : ℝ)) (mv ℓ) / rising ((shiftedGap ς k ℓ : ℝ) + 1) (mv ℓ)) *
    ∏ ℓ ∈ Finset.univ.filter (k < ·),
      rising ((tt (ℓ.val - 1) : ℝ) + 1) (mv ℓ) / rising ((shiftedGap ς k ℓ : ℝ) + 1) (mv ℓ)

/-- Eq. (S195): `Φ = g(R^∞) − g(R^∞_k) + Σ_{ℓ>k} (g(δ^∞_{k,ℓ}) − g(δ^∞_{k,ℓ} + R^∞_ℓ))`,
`R^∞ = Σ_ℓ R^∞_ℓ`, `g(x) = x ln x`. Here `δ ℓ = δ^∞_{k,ℓ}`. -/
def phiRate {d : ℕ} (k : Fin d) (Rinf δ : Fin d → ℝ) : ℝ :=
  gEnt (∑ ℓ, Rinf ℓ) - gEnt (Rinf k) +
    ∑ ℓ ∈ Finset.univ.filter (k < ·), (gEnt (δ ℓ) - gEnt (δ ℓ + Rinf ℓ))

end GeneralQPA


