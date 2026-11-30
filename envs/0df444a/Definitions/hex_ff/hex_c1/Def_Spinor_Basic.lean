-- Prove2me | Definitions.hex_ff.hex_c1.Def_Spinor_Basic
-- name    : Spinor_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T05:57:14.573142+00:00
-- url     : https://prove2.me/theorems/ffc10556-fbd5-546b-a4dc-ee5a7e65c21b
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Basic.lean

import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
set_option autoImplicit false
namespace Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
abbrev SpinorModule (_Q : QuadraticForm R M) := ExteriorAlgebra R M
end Spinor


