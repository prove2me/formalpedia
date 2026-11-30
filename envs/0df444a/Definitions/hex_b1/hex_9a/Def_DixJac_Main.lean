-- Prove2me | Definitions.hex_b1.hex_9a.Def_DixJac_Main
-- name    : DixJac_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:14:48.065646+00:00
-- url     : https://prove2.me/theorems/b19a3fac-527e-5962-9952-f94d2e01a2fa
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Zayn Blore (zblore/fc-dixmier-jacobian; definitions and statements reused under Apache-2.0 from google-deepmind/formal-conjectures; see pinned LICENSE and source headers)'s pinned The Dixmier conjecture implies the Jacobian conjecture and is false in dimension 3 and above development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Main.lean

module
public import Definitions.hex_e9.hex_86.Def_DixJac_Construction
set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial WeylAlgebra JacobianConjecture
namespace DixJac
variable {K : Type*} [Field K] [CharZero K]
noncomputable def cG : MvPolynomial.RegularFunction K (Fin 3) (Fin 3) :=
  ![(1 + 2 * X 0 * X 1) ^ 3 * X 2 + 4 * X 1 ^ 2 * (1 + 2 * X 0 * X 1) * (2 + 3 * (X 0 * X 1)),
    X 1 + 3 * X 0 * (1 + 2 * X 0 * X 1) ^ 2 * X 2 + 12 * X 0 * X 1 ^ 2 * (2 + 3 * (X 0 * X 1)),
    -X 0 + 3 * X 0 ^ 2 * X 1 + X 0 ^ 3 * X 2]
end DixJac


