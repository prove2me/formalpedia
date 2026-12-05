-- Prove2me | Definitions.hex_9b.hex_33.Def_WeilConjectures_Tsen_TsenHeavy2
-- name    : WeilConjectures_Tsen_TsenHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:55:22.532473+00:00
-- url     : https://prove2.me/theorems/9b3307fe-f48f-5f97-83f7-22a0edf01018
-- title:
--   Tsen's theorem: finite extensions of k(t) are C1
-- statement:
--   Let $k$ be algebraically closed and $F$ a finite extension of $k(t)$. Then $F$ is $C_1$ (`isC1_of_finite_ratFunc`). This covers function fields in one variable over $k$.
--
--   **Formalization Note.** Companion file of `WeilConjectures_Tsen_Tsen`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Section 13, definition of quasi-algebraically closed fields and 13.5(b) (Tsen's theorem), p. 86, and Proposition 13.6 with its proof, p. 86–87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b2.hex_a3.Thm_WeilConjectures_Tsen_IsC1_of_finite
import Definitions.hex_0c.hex_1f.Def_WeilConjectures_Tsen_TsenHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tsen's theorem: finite extensions of k(t) are C1 -/

noncomputable section

open MvPolynomial

namespace WeilConjectures.Tsen

theorem isC1_of_finite_ratFunc (k F : Type) [Field k] [IsAlgClosed k] [Field F]
    [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] : IsC1 F :=
  (isC1_ratFunc k).of_finite

end WeilConjectures.Tsen


