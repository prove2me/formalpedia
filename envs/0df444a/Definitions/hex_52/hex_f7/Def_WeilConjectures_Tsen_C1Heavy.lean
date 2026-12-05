-- Prove2me | Definitions.hex_52.hex_f7.Def_WeilConjectures_Tsen_C1Heavy
-- name    : WeilConjectures_Tsen_C1Heavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:55:08.453131+00:00
-- url     : https://prove2.me/theorems/52f71466-4653-57dd-9d11-b4285e9a77ac
-- title:
--   C1 fields form a norm class
-- statement:
--   `normClass_isC1`: the property of being $C_1$ satisfies the two axioms of a **norm class** (`GaloisCohomology.NormClass`): it passes to finite extensions, and for a cyclic Galois extension $L/K$ of a $C_1$ field every element of $K^\times$ is a norm from $L$.
--
--   **Formalization Note.** Companion file of `WeilConjectures_Tsen_C1`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Section 13, definition of quasi-algebraically closed fields and 13.5(b) (Tsen's theorem), p. 86, and Proposition 13.6 with its proof, p. 86–87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b2.hex_a3.Thm_WeilConjectures_Tsen_IsC1_of_finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # C1 fields form a norm class -/

noncomputable section

open MvPolynomial

namespace WeilConjectures.Tsen

section Lang

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]


end Lang

theorem normClass_isC1 : GaloisCohomology.NormClass fun K _ ↦ IsC1 K where
  ext _ _ _ _ _ _ hK := IsC1.of_finite hK
  norm _ _ _ _ _ _ _ _ hK a ha := IsC1.norm_surjective hK a ha

end WeilConjectures.Tsen


