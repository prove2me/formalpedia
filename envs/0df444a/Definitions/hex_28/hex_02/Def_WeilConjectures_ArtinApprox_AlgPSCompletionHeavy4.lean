-- Prove2me | Definitions.hex_28.hex_02.Def_WeilConjectures_ArtinApprox_AlgPSCompletionHeavy4
-- name    : WeilConjectures_ArtinApprox_AlgPSCompletionHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:10.131072+00:00
-- url     : https://prove2.me/theorems/28026cac-7b7e-56c6-b488-64aba8f71b66
-- title:
--   `T_K'` implies approximation for systems over $K[x]$
-- statement:
--   `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. The file proves: `T_K' K n` implies `APIdealPolyCoeffs K n` (approximation in $K\langle x\rangle$ for systems with coefficients in $K[x]$).
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.apIdealPolyCoeffs_of_T_K_prime_of_ringEquiv` (imported as a statement).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.2, p. 44 (Numdam PDF p. 23). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.16 (algebraic Artin approximation), p. 26. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e6.hex_8e.Thm_WeilConjectures_ArtinApprox_apIdealPolyCoeffs_of_T_K_prime_of_ringEquiv
import Definitions.hex_5c.hex_89.Def_WeilConjectures_ArtinApprox_AlgPSCompletionHeavy3
import Definitions.hex_a7.hex_97.Def_WeilConjectures_ArtinApprox_AlgPSCompletion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # `T_K'` implies approximation for systems over $K[x]$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial

namespace WeilConjectures.ArtinApprox

universe u

variable (K : Type u) [Field K] (n : ℕ)

variable {K n}

theorem apIdealPolyCoeffs_of_T_K' (h : T_K' K n) : APIdealPolyCoeffs K n :=
  WeilConjectures.ArtinApprox.apIdealPolyCoeffs_of_T_K_prime_of_ringEquiv h (completionEquiv K n) (completionEquiv_algebraMap K n)

end WeilConjectures.ArtinApprox


