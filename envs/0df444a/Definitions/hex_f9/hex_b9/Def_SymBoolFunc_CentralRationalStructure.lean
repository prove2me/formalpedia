-- Prove2me | Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
-- name    : SymBoolFunc_CentralRationalStructure
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:24:36.87869+00:00
-- url     : https://prove2.me/theorems/f9b91e2e-2eae-540e-a2ac-5233357b4ce1
-- title:
--   The rational central block: a minimal regular recurrence agreeing with the signs on a centered window
-- statement:
--   - **`centralDegreeConstant`** $=10+224/e^{-3}=10+224e^{3}$, an absolute constant in the recurrence-order bound.
--   - **`RationalCentralBlock F r`**: a structure recording everything produced in Sections 4.3–4.6 before the passage to two-sided sequences, for a profile $F$ on $\{0,\ldots,n\}$ and $r\in\mathbb N$. It consists of a start $a$, a length $L$, a rational word $w_0,w_1,\ldots$, a polynomial $p\in\mathbb Q[z]$ and a complex polynomial $\mathcal A$, subject to:
--     1. the block is centered, $2a+L=n+1$, and $\tfrac{e^{-3/2}}{32}\sqrt{nr}\le L\le n/4$;
--     2. $p$ is monic and regular ($p(0)\ne0$), $\deg p\ge1$, and $\deg p\le C\,(n/r)\log n$ with $C=$ `centralDegreeConstant`;
--     3. $w$ satisfies the recurrence $p$ on the window $0,\ldots,L-1$, and the Hankel determinant $\det(w_{i+j})_{0\le i,j<\deg p}$ is nonzero;
--     4. minimality: every nonzero $Q\in\mathbb Q[z]$ satisfied by $w$ on $0,\ldots,L-1$ has $\deg Q\ge\deg p$;
--     5. agreement with the profile: $w_k=2F(a+k)-1$ for $k<L$ (in particular $a+k\le n$);
--     6. $\deg\mathcal A\le n$, and $[z^{a+k}]\mathcal A=w_k$ for $k<L$;
--     7. $|\mathcal A(z)|\le4(n+1)$ on $|z|=1$, and $|\mathcal A(-e^{i\theta})|\le3(n+1)e^{-\kappa_0r}$ for $|\theta|\le\varepsilon_0=e^{-3/2}\sqrt{r/n}$, with $\kappa_0=e^{-3}/256$.
--
--   These properties come from eqs. (4.7)–(4.9), Lemma 4.3, Lemma 4.4 and Section 4.6. The structure is the finite-word version of Theorem 4.1, which then extends $w$ to the two-sided sequence $y$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.3–4.6 (eqs. (4.7)–(4.9), Lemmas 4.3–4.4, proof of Theorem 4.1). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CentralRationalStructure.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters

namespace SymBoolFunc

open Polynomial Filter

/-- An absolute constant in the recurrence degree bound. -/
noncomputable def centralDegreeConstant : ℝ := 10 + 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2

/-- All conclusions of central structure before the arithmetic upgrade. -/
structure RationalCentralBlock {n : ℕ} (F : Profile n) (r : ℕ) where
  start : ℕ
  length : ℕ
  word : ℕ → ℚ
  polynomial : ℚ[X]
  analyticPolynomial : ℂ[X]
  centered : 2 * start + length = n + 1
  length_lower : Real.exp (-(3 / 2 : ℝ)) / 32 * Real.sqrt ((n : ℝ) * r) ≤ length
  length_upper : (length : ℝ) ≤ (n : ℝ) / 4
  monic : polynomial.Monic
  regular : polynomial.coeff 0 ≠ 0
  degree_pos : 0 < polynomial.natDegree
  degree_bound : (polynomial.natDegree : ℝ) ≤ centralDegreeConstant * ((n : ℝ) / r) * Real.log n
  recurrence : PolynomialRecurrenceOn word polynomial 0 length
  nonsingular : hankelDet word 0 polynomial.natDegree ≠ 0
  minimal : ∀ Q : ℚ[X], Q ≠ 0 → PolynomialRecurrenceOn word Q 0 length →
    polynomial.natDegree ≤ Q.natDegree
  profile_agreement : ∀ k, k < length → ∃ h : start + k < n + 1,
    word k = signProfile F ⟨start + k, h⟩
  analytic_degree : analyticPolynomial.natDegree ≤ n
  coefficient_agreement : ∀ k, k < length → analyticPolynomial.coeff (start + k) = (word k : ℂ)
  global_bound : ∀ z : ℂ, ‖z‖ = 1 → ‖analyticPolynomial.eval z‖ ≤ 4 * (n + 1 : ℝ)
  arc_bound : ∀ θ : ℝ, |θ| ≤ smallArcRadius n r →
    ‖analyticPolynomial.eval (arcPoint θ)‖ ≤ 3 * (n + 1 : ℝ) * Real.exp (-flatteningDecay * r)

end SymBoolFunc


