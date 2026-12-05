-- Prove2me | Definitions.hex_d4.hex_ce.Def_WeilConjectures_ArtinApprox_SepReductionHeavy1
-- name    : WeilConjectures_ArtinApprox_SepReductionHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:13.001574+00:00
-- url     : https://prove2.me/theorems/d4cecd5a-df94-58e8-b708-36911ef51fc4
-- title:
--   The order-one approximation property over a perfect field
-- statement:
--   For a perfect field $K$ and a local ring $B$ essentially of finite type over $K$, the file proves that $B^h$ has the order-one approximation property along $\mathfrak m_BB^h$ (Lean `AP₁Ideal`): every $A$-algebra map from a finitely presented algebra to the completion agrees modulo $\mathfrak m_B$ with a map to $B^h$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.Sep.apIdeal_pairHenselization_of_perfectField` (imported as a statement).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Theorem 1.10, p. 26 (Numdam PDF p. 5). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_93.hex_a6.Thm_WeilConjectures_ArtinApprox_Sep_apIdeal_pairHenselization_of_perfectField
import Definitions.hex_9f.hex_a9.Def_WeilConjectures_ArtinApprox_ApproximationPropertyHeavy1
import Definitions.hex_10.hex_a0.Def_WeilConjectures_ArtinApprox_SepReduction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The order-one approximation property over a perfect field -/

noncomputable section

set_option linter.style.haveILetI false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox.Sep

universe u

section AllPoints

theorem ap₁Ideal_pairHenselization_of_perfectField (K : Type u) [Field K] [PerfectField K]
    (B : Type u) [CommRing B] [IsLocalRing B] [Algebra K B] [Algebra.EssFiniteType K B] :
    AP₁Ideal (pairHenselization (maximalIdeal B))
      ((maximalIdeal B).map (algebraMap B (pairHenselization (maximalIdeal B)))) :=
  (WeilConjectures.ArtinApprox.Sep.apIdeal_pairHenselization_of_perfectField K B).ap₁Ideal

end AllPoints

end WeilConjectures.ArtinApprox.Sep


