-- Prove2me | Definitions.hex_2a.hex_c7.Def_WeilConjectures_ArtinApprox_AlgPSCompletionHeavy5
-- name    : WeilConjectures_ArtinApprox_AlgPSCompletionHeavy5
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:58.261061+00:00
-- url     : https://prove2.me/theorems/2ac7beb9-e212-5fd7-942a-f6ce3e1eb1ec
-- title:
--   `T_K` implies approximation for systems over $K[x]$
-- statement:
--   `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. The file proves: `T_K K n` implies `APIdealPolyCoeffs K n`.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.T_K_prime_of_T_K` (imported as a statement).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.2, p. 44 (Numdam PDF p. 23). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.16 (algebraic Artin approximation), p. 26. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_bb.hex_ba.Thm_WeilConjectures_ArtinApprox_T_K_prime_of_T_K
import Definitions.hex_28.hex_02.Def_WeilConjectures_ArtinApprox_AlgPSCompletionHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # `T_K` implies approximation for systems over $K[x]$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial

namespace WeilConjectures.ArtinApprox

universe u

variable (K : Type u) [Field K] (n : ℕ)

variable {K n}

theorem apIdealPolyCoeffs_of_T_K (h : T_K K n) : APIdealPolyCoeffs K n :=
  apIdealPolyCoeffs_of_T_K' (WeilConjectures.ArtinApprox.T_K_prime_of_T_K h)

end WeilConjectures.ArtinApprox


