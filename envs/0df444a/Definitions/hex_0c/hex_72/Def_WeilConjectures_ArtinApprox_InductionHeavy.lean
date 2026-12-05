-- Prove2me | Definitions.hex_0c.hex_72.Def_WeilConjectures_ArtinApprox_InductionHeavy
-- name    : WeilConjectures_ArtinApprox_InductionHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:10.804457+00:00
-- url     : https://prove2.me/theorems/0c729f6b-f25b-561c-880d-11172222fb4e
-- title:
--   Artin approximation for subalgebras of $K[[x]]$, all $n$
-- statement:
--   `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. The file proves `T_K' K n` and `T_K K n` for every $n$, by induction on $n$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.Induction.T_K_prime_succ` (imported as a statement).
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.1 and its proof by induction on n, p. 15–17. M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.12 and its proof, (5.13)–(5.19), pp. 48–49 (Numdam PDF pp. 27–28). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0f.hex_fc.Def_WeilConjectures_ArtinApprox_Lemma512
import Definitions.hex_03.hex_1c.Def_WeilConjectures_ArtinApprox_Lemma512Generic
import Definitions.hex_84.hex_50.Def_WeilConjectures_ArtinApprox_Lemma512Restrict
import Definitions.hex_d4.hex_4e.Def_WeilConjectures_ArtinApprox_Tougeron
import Theorems.hex_cd.hex_8d.Thm_WeilConjectures_ArtinApprox_Induction_T_K_prime_succ
import Definitions.hex_d0.hex_9f.Def_WeilConjectures_ArtinApprox_Induction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Artin approximation for subalgebras of $K[[x]]$, all $n$ -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Induction

open IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K]

attribute [local instance] ChainRule.isDomain_mvPowerSeries

theorem t_K' : ∀ n : ℕ, T_K' K n
  | 0 => T_K'_zero
  | n + 1 => WeilConjectures.ArtinApprox.Induction.T_K_prime_succ (T_K.of_T_K' (t_K' n))

theorem t_K (n : ℕ) : T_K K n :=
  T_K.of_T_K' (t_K' n)

end WeilConjectures.ArtinApprox.Induction


