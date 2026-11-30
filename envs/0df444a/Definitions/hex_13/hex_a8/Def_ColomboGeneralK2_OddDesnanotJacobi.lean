-- Prove2me | Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
-- name    : ColomboGeneralK2_OddDesnanotJacobi
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:16:42.892123+00:00
-- url     : https://prove2.me/theorems/13a80d03-ec75-52a8-b8f9-e487ca86d355
-- title:
--   Odd Desnanot Jacobi
-- statement:
--   Definitions and structural lemmas for Odd Desnanot Jacobi, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDesnanotJacobi.lean

import Mathlib.LinearAlgebra.Matrix.SchurComplement
set_option autoImplicit true
namespace ColomboGeneralK2
namespace OddDesnanotJacobi
open Matrix
variable {R : Type*} [CommRing R]
def border {n : Nat} (a : R) (b : Fin n → R) (c : Fin n → R)
    (D : Matrix (Fin n) (Fin n) R) : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R :=
  Matrix.fromBlocks (fun _ _ => a) (fun _ j => b j) (fun i _ => c i) D
end OddDesnanotJacobi
end ColomboGeneralK2


