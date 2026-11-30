-- Prove2me | solution 1 for ColomboGeneralK2.recursivePf_eq_localPf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:03.58568+00:00
-- url     : https://prove2.me/submissions/ba721adb-8965-4509-b154-1c97dbfa4d16

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Theorems.hex_a3.hex_a4.Thm_ColomboGeneralK2_localPf_canonical_even_recurrence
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
theorem _root_.solution (m : Nat)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    recursivePf m A = localPf A (List.ofFn id) := by
  induction m with
  | zero => rfl
  | succ n ih =>
      rw [localPf_canonical_even_recurrence]
      simp only [recursivePf]
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih]
end ColomboGeneralK2
