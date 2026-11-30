-- Prove2me | solution 1 for ColomboGeneralK2.p4_hcompl_of_natural_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:24.738264+00:00
-- url     : https://prove2.me/submissions/fe20227f-ae5d-417e-b1d8-455df2f4c3a0

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Theorems.hex_13.hex_aa.Thm_ColomboGeneralK2_selectedPairDetFinset_complement_of_natural_normalized_eq

set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution
    {R : Type*} [CommRing R] {m : Nat}
    (X : Fin (m + 2) → Fin (2 * m) → Fin 2 → R)
    (Y : Fin (m + 2) → Fin 4 → Fin 2 → R)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (C : Matrix (Fin 4) (Fin (2 * m)) R)
    (hX : naturalReindexedX X = A * normalizedTop C)
    (hY : naturalReindexedY Y = normalizedKernel C)
    (V : R) (hV : A.det = V) :
    ∀ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m,
      selectedPairDetFinset X S =
        V * selectedPairDetFinset (m := 2) Y Sᶜ := by
  intro S hS
  exact selectedPairDetFinset_complement_of_natural_normalized_eq
    X Y A C hX hY V hV S (Finset.mem_powersetCard.mp hS).2
end ColomboGeneralK2
