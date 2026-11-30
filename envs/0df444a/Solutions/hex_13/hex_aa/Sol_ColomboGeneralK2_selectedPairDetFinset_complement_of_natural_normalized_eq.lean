-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairDetFinset_complement_of_natural_normalized_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:19:59.522709+00:00
-- url     : https://prove2.me/submissions/f73efd4f-2a1d-4dcb-b0b0-427bbd854982

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Theorems.hex_7c.hex_5c.Thm_ColomboGeneralK2_selectedPairDetFinset_complement_of_natural_normalized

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
    (V : R) (hV : A.det = V)
    (S : Finset (Fin (m + 2))) (hs : S.card = m) :
    selectedPairDetFinset X S =
      V * selectedPairDetFinset (m := 2) Y Sᶜ := by
  rw [← hV]
  exact selectedPairDetFinset_complement_of_natural_normalized
    X Y A C hX hY S hs
end ColomboGeneralK2
