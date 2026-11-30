-- Prove2me | solution 1 for ColomboGeneralK2.localPfAux_stable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:23:32.823315+00:00
-- url     : https://prove2.me/submissions/f72a05b9-c4f5-4bef-8705-0c75754e4b31

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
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
theorem _root_.solution (A : I → I → R) (is : List I) (n : Nat)
    (h : is.length ≤ n) :
    localPfAux A (n + 1) is = localPfAux A n is := by
  induction n generalizing is with
  | zero =>
      cases is with
      | nil => rfl
      | cons i is => simp at h
  | succ n ih =>
      cases is with
      | nil => rfl
      | cons i is =>
          have htail : is.length ≤ n := by simpa using h
          simp only [localPfAux]
          apply Finset.sum_congr rfl
          intro k hk
          congr 1
          apply ih
          have herase := List.length_eraseIdx_add_one k.isLt
          omega
end ColomboGeneralK2
