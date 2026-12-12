-- Prove2me | Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
-- name    : SymBoolFunc_FlatteningPolynomial
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:23:21.171532+00:00
-- url     : https://prove2.me/theorems/4dbd11dd-ea2c-5537-b658-c4f2db00261f
-- title:
--   Coefficient polynomials, the arc point $-e^{i\theta}$, the central block $J_0$ and the polynomial $\mathcal A$
-- statement:
--   The construction of Section 4.3.
--
--   - **`coefficientPolynomial H`** $=\sum_{k=0}^nH_kz^k$ for a finite coefficient sequence $H=(H_0,\ldots,H_n)$.
--   - **`arcPoint θ`** $=e^{i(\pi+\theta)}=-e^{i\theta}$, the point of $\mathbb T$ at angle $\theta$ from $-1$.
--   - **`flattenedPolynomial H J a b`**: the polynomial whose coefficient at $k$ is $H_k$ for $k\in J$ and $b_kH_k$ otherwise, where $b_k=(n+1)\int_a^b\binom nkp^k(1-p)^{n-k}\,dp$ is the flattening weight.
--   - **`centralWindow n r`** $=J_0=\{k\in\{0,\ldots,n\}:|k-n/2|\le n\tau_0/4\}$, with $\tau_0=\tanh(\varepsilon_0/2)$.
--   - **`centralPolynomial H r`**: the flattened polynomial for $J=J_0$ and $[a,b]=[p_-,p_+]=[(1-\tau_0)/2,(1+\tau_0)/2]$. Applied to the sign word $H=Z$ this is the polynomial of eq. (4.7),
--   $$\mathcal A(z)=\sum_{k=0}^nb_kZ_kz^k+\sum_{k\in J_0}(1-b_k)Z_kz^k .$$
--
--   Its coefficients on $J_0$ are exactly $Z_k$. By (4.8), $|\mathcal A|\le4(n+1)$ on $\mathbb T$ and $|\mathcal A(-e^{i\theta})|\le3(n+1)e^{-\kappa_0r}$ for $|\theta|\le\varepsilon_0$. This spectral hole forces the integer Hankel determinants of $Z$ on $J_0$ to vanish (Lemma 4.3), which leads to the central recurrence (Theorem 4.1).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.3, eqs. (4.7)–(4.9) (polynomial $\mathcal A$ and block $J_0$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/FlatteningPolynomial.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow

namespace SymBoolFunc

open Polynomial Finset MeasureTheory Set

/-- The generating polynomial of a finite coefficient sequence. -/
noncomputable def coefficientPolynomial {K : Type*} [Semiring K] {n : ℕ}
    (H : Fin (n + 1) → K) : K[X] :=
  ∑ k : Fin (n + 1), monomial k.val (H k)

/-- The angular parametrization of the arc centered at `-1`. -/
noncomputable def arcPoint (θ : ℝ) : ℂ := Complex.exp ((Real.pi + θ : ℝ) * Complex.I)

/-- Correction of selected coefficients to the original data. -/
noncomputable def flattenedPolynomial {n : ℕ} (H : Fin (n + 1) → ℂ)
    (J : Finset (Fin (n + 1))) (a b : ℝ) : ℂ[X] :=
  coefficientPolynomial (fun k ↦ if k ∈ J then H k else (flatteningWeight n k.val a b : ℂ) * H k)

/-- The initially matched central window, as a finite set of weight indices. -/
noncomputable def centralWindow (n r : ℕ) : Finset (Fin (n + 1)) := by
  classical
  exact univ.filter (fun k ↦ |(k.val : ℝ) - n / 2| ≤ n * tiltWidth n r / 4)

/-- The polynomial `𝒜` constructed before trimming the central recurrence block. -/
noncomputable def centralPolynomial {n : ℕ} (H : Fin (n + 1) → ℂ) (r : ℕ) : ℂ[X] :=
  flattenedPolynomial H (centralWindow n r) ((1 - tiltWidth n r) / 2)
    ((1 + tiltWidth n r) / 2)

end SymBoolFunc


