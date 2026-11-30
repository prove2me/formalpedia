-- Prove2me | Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
-- name    : ColomboGeneralK2_OddDeBruijnFinite
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:30:01.329036+00:00
-- url     : https://prove2.me/theorems/fb82ecb4-0048-4666-bbbb-e0cd1fae4363
-- title:
--   Odd De Bruijn Finite
-- statement:
--   Definitions and structural lemmas for Odd De Bruijn Finite, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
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
namespace ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]
abbrev InjectiveTuple (m s : Nat) :=
  {x : Fin m → Fin s // Function.Injective x}
abbrev LabelSet (m s : Nat) :=
  {S : Finset (Fin s) // S ∈ (Finset.univ : Finset (Fin s)).powersetCard m}
def tupleImage {m s : Nat} (x : InjectiveTuple m s) : LabelSet m s :=
  ⟨Finset.univ.image x.1, by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ x.2]
    simp⟩
def tupleOf {m s : Nat} (S : LabelSet m s) (σ : Equiv.Perm (Fin m)) :
    InjectiveTuple m s :=
  ⟨fun q ↦ ((sortedPairEquiv S.1 (Finset.mem_powersetCard.mp S.2).2) (σ q)).1,
    by
      intro q r h
      apply σ.injective
      apply (sortedPairEquiv S.1 (Finset.mem_powersetCard.mp S.2).2).injective
      exact Subtype.ext h⟩
theorem tupleImage_tupleOf {m s : Nat} (S : LabelSet m s)
    (σ : Equiv.Perm (Fin m)) : tupleImage (tupleOf S σ) = S := by
  apply Subtype.ext
  change Finset.univ.image (tupleOf S σ).1 = S.1
  ext t
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq⟩
    rw [← hq]
    exact ((sortedPairEquiv S.1 (Finset.mem_powersetCard.mp S.2).2) (σ q)).2
  · intro ht
    let e := sortedPairEquiv S.1 (Finset.mem_powersetCard.mp S.2).2
    refine ⟨σ.symm (e.symm ⟨t, ht⟩), ?_⟩
    simp only [tupleOf, Equiv.apply_symm_apply]
    change (sortedPairVectorOfCard S.1
      (Finset.mem_powersetCard.mp S.2).2).get (e.symm ⟨t, ht⟩) = t
    rw [← sortedPairEquiv_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
def tupleTerm {m s : Nat} (Z : Fin s → Fin (2 * m) → Fin 2 → R)
    (w : Fin s → R) (x : Fin m → Fin s) : R :=
  (∏ q, w (x q)) * (selectedPairMatrix Z (List.Vector.ofFn x)).det
end ColomboGeneralK2


