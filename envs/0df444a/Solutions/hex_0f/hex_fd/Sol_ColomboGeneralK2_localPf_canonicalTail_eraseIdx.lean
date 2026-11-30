-- Prove2me | solution 1 for ColomboGeneralK2.localPf_canonicalTail_eraseIdx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:25:12.032132+00:00
-- url     : https://prove2.me/submissions/12fa1020-6ea9-4998-9914-aa840ed44405

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Theorems.hex_29.hex_22.Thm_ColomboGeneralK2_localPf_map
import Theorems.hex_f9.hex_e1.Thm_ColomboGeneralK2_canonicalTail_eraseIdx
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2
variable {R I J : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R)
    (k : Fin (2 * n + 1)) :
    localPf A
        ((List.ofFn (fun row : Fin (2 * n + 1) ↦
          (Fin.succ row : Fin (2 * (n + 1))))).eraseIdx k) =
      localPf
        (A.submatrix (fun row ↦ Fin.succ (k.succAbove row))
          (fun col ↦ Fin.succ (k.succAbove col)))
        (List.ofFn id) := by
  rw [canonicalTail_eraseIdx]
  let f : Fin (2 * n) → Fin (2 * (n + 1)) :=
    fun row ↦ Fin.succ (k.succAbove row)
  have hrows :
      List.ofFn f = (List.ofFn id : List (Fin (2 * n))).map f := by
    simpa only [id_eq] using
      (List.ofFn_comp' (id : Fin (2 * n) → Fin (2 * n)) f)
  change localPf (fun row col ↦ A row col) (List.ofFn f) =
    localPf (fun row col ↦ A (f row) (f col)) (List.ofFn id)
  rw [hrows, localPf_map]
end ColomboGeneralK2
