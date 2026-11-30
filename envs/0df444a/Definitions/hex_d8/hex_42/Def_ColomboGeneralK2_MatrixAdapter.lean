-- Prove2me | Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
-- name    : ColomboGeneralK2_MatrixAdapter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:18:23.35343+00:00
-- url     : https://prove2.me/theorems/d8422cfe-56fb-4e08-8eb1-b716d38c6924
-- title:
--   Matrix Adapter
-- statement:
--   Definitions and structural lemmas for Matrix Adapter, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/MatrixAdapter.lean

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
namespace ColomboGeneralK2
section LiteralPullback
variable {R I : Type*} [CommRing R] [LinearOrder I]
abbrev ambientPairIndex (U : Finset I) := {t // t ∈ U} × Fin 2
def ambientPairMatrix {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (U : Finset I) : Matrix (Fin (2 * m)) (ambientPairIndex U) R :=
  fun row col ↦ Z col.1.1 row col.2
def skewPairBlock (a : R) : Matrix (Fin 2) (Fin 2) R :=
  ![![0, a], ![-a, 0]]
def antiDiagonalBlockMatrix (w : I → R) (U : Finset I) :
    Matrix (ambientPairIndex U) (ambientPairIndex U) R :=
  fun p q ↦ if p.1 = q.1 then skewPairBlock (w p.1.1) p.2 q.2 else 0
end LiteralPullback
section SelectedColumns
variable {R I : Type*} [LinearOrder I]
def selectedPairColumnEquiv {m : Nat} (S : Finset I) (hs : S.card = m) :
    Fin (2 * m) ≃ ambientPairIndex S :=
  (pairColumnEquiv m).symm.trans
    ((sortedPairEquiv S hs).prodCongr (Equiv.refl (Fin 2)))
end SelectedColumns
end ColomboGeneralK2


