-- Prove2me | Definitions.hex_9a.hex_88.Def_DixJac_Pad
-- name    : DixJac_Pad
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:23:34.229148+00:00
-- url     : https://prove2.me/theorems/9a886958-7fc6-5e6a-9eec-037405f97d23
-- title:
--   Pad
-- statement:
--   Definitions and structural lemmas for Pad, from Zayn Blore (zblore/fc-dixmier-jacobian; definitions and statements reused under Apache-2.0 from google-deepmind/formal-conjectures; see pinned LICENSE and source headers)'s pinned The Dixmier conjecture implies the Jacobian conjecture and is false in dimension 3 and above development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Pad.lean

module
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial JacobianConjecture
namespace DixJac
variable {K : Type*} [Field K] {n : ℕ}
def padEquiv (hn : 3 ≤ n) : Fin 3 ⊕ Fin (n - 3) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))
noncomputable def padCoord (hn : 3 ≤ n) : Fin 3 ⊕ Fin (n - 3) → MvPolynomial (Fin n) K
  | Sum.inl a => rename (padEquiv hn ∘ Sum.inl) (cG a)
  | Sum.inr b => X (padEquiv hn (Sum.inr b))
noncomputable def padG (hn : 3 ≤ n) : MvPolynomial.RegularFunction K (Fin n) (Fin n) :=
  fun i => padCoord hn ((padEquiv hn).symm i)
def padPoint (hn : 3 ≤ n) (q : Fin 3 → K) : Fin n → K :=
  fun i => Sum.elim q 0 ((padEquiv hn).symm i)
end DixJac


