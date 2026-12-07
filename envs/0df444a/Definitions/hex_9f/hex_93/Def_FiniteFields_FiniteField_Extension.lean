-- Prove2me | Definitions.hex_9f.hex_93.Def_FiniteFields_FiniteField_Extension
-- name    : FiniteFields_FiniteField_Extension
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:20.313768+00:00
-- url     : https://prove2.me/theorems/9f9375a3-5a56-5ff0-96e8-aa98fa930ac7
-- title:
--   The instance that a successor natural number is nonzero
-- statement:
--   The file contains a single instance.
--
--   - `instNeZeroNatHAddOfNat_finiteFields`: for every natural number $n$, the number $n+1$ is nonzero (`NeZero (n + 1)`). Registered as an instance.
--
--   The file declares variables for a finite field $k$ of characteristic $p$, but the instance does not use them: it is a statement about natural numbers only. The file contains no statement about field extensions.
--
--   **Formalization Note.** The instance lets `ZMod (n + 1)` and similar constructions find the hypothesis `NeZero` automatically.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.SetTheory.Cardinal.Finite
set_option autoImplicit false

noncomputable section

namespace FiniteFields

variable (k : Type*) [Field k] [Finite k]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

instance instNeZeroNatHAddOfNat_finiteFields (n : ℕ) : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩

end FiniteFields

end


