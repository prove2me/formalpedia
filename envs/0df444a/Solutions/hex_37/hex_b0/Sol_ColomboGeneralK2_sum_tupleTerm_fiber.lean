-- Prove2me | solution 1 for ColomboGeneralK2.sum_tupleTerm_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:21:43.530141+00:00
-- url     : https://prove2.me/submissions/ce7259b5-f8e1-4fa0-99dc-5387f5b7a537

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Theorems.hex_1d.hex_5b.Thm_ColomboGeneralK2_tupleOf_injective
import Theorems.hex_b0.hex_d0.Thm_ColomboGeneralK2_tupleOf_surjective_fiber
import Theorems.hex_d3.hex_54.Thm_ColomboGeneralK2_tupleTerm_comp_perm
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_56.hex_6d.Thm_ColomboGeneralK2_selectedPairDetFinset_eq
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign
attribute [local simp] ColomboGeneralK2.naturalFinsetShuffle_sign
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R) (w : Fin s → R)
    (S : LabelSet m s) :
    (∑ x : {x : InjectiveTuple m s // tupleImage x = S}, tupleTerm Z w x.1.1) =
      (m.factorial : R) *
        ((∏ t ∈ S.1, w t) * selectedPairDetFinset Z S.1) := by
  classical
  let f : Equiv.Perm (Fin m) → {x : InjectiveTuple m s // tupleImage x = S} :=
    fun σ ↦ ⟨tupleOf S σ, tupleImage_tupleOf S σ⟩
  have hf : Function.Bijective f := ⟨by
      intro σ τ h
      apply tupleOf_injective S
      exact congrArg Subtype.val h,
    tupleOf_surjective_fiber S⟩
  have hsum : (∑ x : {x : InjectiveTuple m s // tupleImage x = S},
      tupleTerm Z w x.1.1) =
      ∑ σ : Equiv.Perm (Fin m), tupleTerm Z w (tupleOf S σ).1 := by
    symm
    apply Fintype.sum_bijective f hf
    intro σ
    rfl
  rw [hsum]
  have hconst : ∀ σ : Equiv.Perm (Fin m),
      tupleTerm Z w (tupleOf S σ).1 =
        tupleTerm Z w (tupleOf S (Equiv.refl _)).1 := by
    intro σ
    simpa [tupleOf, Function.comp_def] using
      tupleTerm_comp_perm Z w (tupleOf S (Equiv.refl _)).1 σ
  calc
    _ = ∑ _ : Equiv.Perm (Fin m),
        tupleTerm Z w (tupleOf S (Equiv.refl _)).1 := by
      apply Finset.sum_congr rfl
      intro σ _
      exact hconst σ
    _ = (Fintype.card (Equiv.Perm (Fin m)) : R) *
        tupleTerm Z w (tupleOf S (Equiv.refl _)).1 := by simp
    _ = _ := by
      rw [Fintype.card_perm, Fintype.card_fin]
      congr 1
      have hvector : List.Vector.ofFn (tupleOf S (Equiv.refl _)).1 =
          sortedPairVectorOfCard S.1 (Finset.mem_powersetCard.mp S.2).2 := by
        apply List.Vector.eq
        simp [tupleOf, sortedPairEquiv_apply]
      have hweight : (∏ q, w ((tupleOf S (Equiv.refl _)).1 q)) =
          ∏ t ∈ S.1, w t := by
        let e := sortedPairEquiv S.1 (Finset.mem_powersetCard.mp S.2).2
        calc
          _ = ∏ q, w ((e q).1) := by simp [tupleOf, e]
          _ = ∏ t : S.1, w t := e.prod_comp (fun t ↦ w t)
          _ = _ := by rw [← Finset.prod_attach S.1 w, Finset.attach_eq_univ]
      unfold tupleTerm
      rw [hweight, hvector]
      rw [show (selectedPairMatrix Z
        (sortedPairVectorOfCard S.1 (Finset.mem_powersetCard.mp S.2).2)).det =
          selectedPairDetFinset Z S.1 by
        simpa [selectedPairDet] using (selectedPairDetFinset_eq Z S.1
          (Finset.mem_powersetCard.mp S.2).2).symm]
end ColomboGeneralK2
