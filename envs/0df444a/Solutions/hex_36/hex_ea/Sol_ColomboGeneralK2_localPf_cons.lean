-- Prove2me | solution 1 for ColomboGeneralK2.localPf_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:24:01.172447+00:00
-- url     : https://prove2.me/submissions/c064c3cb-6bf4-4416-a13d-1dc2281d43ef

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Theorems.hex_31.hex_61.Thm_ColomboGeneralK2_localPfAux_stable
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
theorem _root_.solution (A : I → I → R) (i : I) (is : List I) :
    localPf A (i :: is) =
      ∑ k : Fin is.length,
        (-1 : R) ^ (k : Nat) * A i (is.get k) * localPf A (is.eraseIdx k) := by
  simp only [localPf, localPfAux]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  calc
    localPfAux A is.length (is.eraseIdx k) =
        localPfAux A ((is.eraseIdx k).length + 1) (is.eraseIdx k) := by
      rw [List.length_eraseIdx_add_one k.isLt]
    _ = localPfAux A (is.eraseIdx k).length (is.eraseIdx k) :=
      localPfAux_stable A _ _ (by rfl)
end ColomboGeneralK2
