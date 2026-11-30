-- Prove2me | Definitions.hex_79.hex_8a.Def_Spinor_Notation
-- name    : Spinor_Notation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T05:54:17.297453+00:00
-- url     : https://prove2.me/theorems/798ad697-2ffe-525e-b6b7-7d43b901c409
-- title:
--   Notation
-- statement:
--   Definitions and structural lemmas for Notation, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Notation.lean

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
set_option autoImplicit false
namespace Spinor
universe uR uM
variable (R : Type uR) [CommRing R]
variable (M : Type uM) [AddCommGroup M] [Module R M]
abbrev Cl (Q : QuadraticForm R M) := CliffordAlgebra Q
abbrev Ext := ExteriorAlgebra R M
end Spinor


