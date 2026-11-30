-- Prove2me | solution 1 for ColomboGeneralK2.selectedComplementPairEquiv_apply_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:22:31.149867+00:00
-- url     : https://prove2.me/submissions/2254845f-091b-4d9c-b5ae-dadede2c22d7

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor

set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (S : Finset (Fin (m + 2))) (hs : S.card = m) (hc : Sᶜ.card = 2)
    (q : Fin m) :
    selectedComplementPairEquiv S hs hc (Sum.inl q) =
      (sortedPairVectorOfCard S hs).get q := by
  rfl
end ColomboGeneralK2
