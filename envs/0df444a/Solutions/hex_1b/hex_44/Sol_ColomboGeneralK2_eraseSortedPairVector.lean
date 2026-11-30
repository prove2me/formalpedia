-- Prove2me | solution 1 for ColomboGeneralK2.eraseSortedPairVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:28.224429+00:00
-- url     : https://prove2.me/submissions/830ed0fb-dd06-45c9-aaee-c6b59d39f448

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_bd.hex_54.Thm_ColomboGeneralK2_sort_erase
import Theorems.hex_ef.hex_2c.Thm_ColomboGeneralK2_erasePairVector_eq_eraseIdx
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol


attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply

set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution {I : Type*} [LinearOrder I] {n : Nat} (S : Finset I)
    (hs : S.card = n + 1) (h : Fin (n + 1)) :
    let v := sortedPairVectorOfCard S hs
    erasePairVector v h =
      sortedPairVectorOfCard (S.erase (v.get h)) (by
        rw [Finset.card_erase_of_mem]
        · omega
        · exact sortedPairVectorOfCard_get_mem S hs h) := by
  dsimp only
  rw [erasePairVector_eq_eraseIdx]
  apply Subtype.ext
  simp only [sortedPairVectorOfCard, List.Vector.eraseIdx, List.Vector.get]
  rw [sort_erase]
  symm
  have herase := (Finset.sort_nodup S (fun a b ↦ a ≤ b)).erase_get
    (h.cast (by simpa using hs.symm))
  rw [Fin.val_cast] at herase
  exact herase
end ColomboGeneralK2
