-- Prove2me | solution 1 for ColomboGeneralK2.OddDesnanotJacobi.desnanot_jacobi_border_field
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:03.140077+00:00
-- url     : https://prove2.me/submissions/57d91037-de01-49a9-83c2-4deda618f648

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Theorems.hex_ce.hex_7a.Thm_ColomboGeneralK2_OddDesnanotJacobi_desnanot_jacobi_border

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddDesnanotJacobi
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddDesnanotJacobi
theorem _root_.solution {K : Type*} [Field K] {n : Nat}
    (A : Matrix (Fin 2) (Fin 2) K)
    (B : Matrix (Fin 2) (Fin n) K)
    (C : Matrix (Fin n) (Fin 2) K)
    (D : Matrix (Fin n) (Fin n) K) (hD : D.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det * D.det =
      (border (A 0 0) (B 0) (fun i => C i 0) D).det *
          (border (A 1 1) (B 1) (fun i => C i 1) D).det -
        (border (A 0 1) (B 0) (fun i => C i 1) D).det *
          (border (A 1 0) (B 1) (fun i => C i 0) D).det := by
  letI : Invertible D.det := invertibleOfNonzero hD
  letI : Invertible D := Matrix.invertibleOfDetInvertible D
  exact desnanot_jacobi_border A B C D
end ColomboGeneralK2.OddDesnanotJacobi
