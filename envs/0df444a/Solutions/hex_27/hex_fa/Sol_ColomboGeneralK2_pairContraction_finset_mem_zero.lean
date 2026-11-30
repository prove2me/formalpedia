-- Prove2me | solution 1 for ColomboGeneralK2.pairContraction_finset_mem_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:24:00.444033+00:00
-- url     : https://prove2.me/submissions/c343eea7-d798-42fd-b52d-83314296279c

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_56.hex_6d.Thm_ColomboGeneralK2_selectedPairDetFinset_eq
import Theorems.hex_7a.hex_3a.Thm_ColomboGeneralK2_pairContraction_mem_zero
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol


attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (S : Finset I) (hs : S.card = n) {t : I} (ht : t ∈ S) :
    (∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
        selectedPairDetFinset (eraseFirstPartnerRows Z k) S) = 0 := by
  let e := sortedPairEquiv S hs
  let h : Fin n := e.symm ⟨t, ht⟩
  have heq : (sortedPairVectorOfCard S hs).get h = t := by
    rw [← sortedPairEquiv_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
  have hz := pairContraction_mem_zero Z (sortedPairVectorOfCard S hs) h
  calc
    _ = ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
          selectedPairDet (eraseFirstPartnerRows Z k) (sortedPairVectorOfCard S hs) := by
      apply Fintype.sum_congr
      intro k
      rw [selectedPairDetFinset_eq _ _ hs]
    _ = 0 := by simpa only [heq] using hz
end ColomboGeneralK2
