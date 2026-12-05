-- Prove2me | Definitions.hex_09.hex_cf.Def_FiniteFields_FiniteField_ExtensionComplement
-- name    : FiniteFields_FiniteField_ExtensionComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:25:05.671997+00:00
-- url     : https://prove2.me/theorems/09cfc955-b840-57f9-89dd-534af4b3127c
-- title:
--   Cardinality of the finite field extension of degree n + 1
-- statement:
--   For a finite field $k$ of characteristic $p$ and $n\in\mathbb N$, the extension `Extension k p n` of degree $n+1$ has $|k|^{n+1}$ elements (`natCard_extension`).
--
--   **Formalization Note.** A complement to the published file `FiniteFields_Dwork_Foundations`, which defines `Extension` but not this lemma.
-- source:
--   Standard (Lang, Algebra, V, §5). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cardinality of the finite field extension of degree n + 1 -/

noncomputable section

namespace FiniteFields

variable (k : Type*) [Field k] [Finite k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem natCard_extension (n : ℕ) :
    Nat.card (Extension k p n) = Nat.card k ^ (n + 1) := by
  exact FiniteField.natCard_extension k p (n + 1)

end FiniteFields


