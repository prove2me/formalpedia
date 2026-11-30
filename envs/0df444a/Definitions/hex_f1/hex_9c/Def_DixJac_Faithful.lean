-- Prove2me | Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
-- name    : DixJac_Faithful
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:56:18.520434+00:00
-- url     : https://prove2.me/theorems/f19c397a-8816-5bfd-9456-5e03fa30cdc9
-- title:
--   Faithful
-- statement:
--   Definitions and structural lemmas for Faithful, from Zayn Blore (zblore/fc-dixmier-jacobian; definitions and statements reused under Apache-2.0 from google-deepmind/formal-conjectures; see pinned LICENSE and source headers)'s pinned The Dixmier conjecture implies the Jacobian conjecture and is false in dimension 3 and above development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial
namespace WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
noncomputable def nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ :=
  (Finsupp.liftAddHom fun b =>
    (AddMonoidHom.mulRight (η R σ (monomial b 1))).comp (ι R σ).toRingHom.toAddMonoidHom).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
variable [IsDomain R] [CharZero R]
end WeylAlgebra


