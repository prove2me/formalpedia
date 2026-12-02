-- Prove2me | Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
-- name    : MarshallHall_GrushkoReduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:07:01.332024+00:00
-- url     : https://prove2.me/theorems/04c8f800-0248-54bc-9cf2-6e0f471a8028
-- title:
--   Grushko Reduction
-- statement:
--   Definitions and structural lemmas for Grushko Reduction, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl


set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
namespace MarshallHall
namespace GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
def binaryFamily (G H : Type u) : Bool → Type u
  | false => G
  | true => H
instance binaryFamilyGroup (G H : Type u) [Group G] [Group H] :
    ∀ b, Group (binaryFamily G H b) := by
  intro b
  cases b
  · change Group G
    exact inferInstance
  · change Group H
    exact inferInstance
noncomputable instance binaryFamilyDecidableEq (G H : Type u) :
    ∀ b, DecidableEq (binaryFamily G H b) := by
  intro b
  cases b <;> exact Classical.decEq _
abbrev binaryIndexedProduct :=
  Monoid.CoprodI (binaryFamily G H)
def indexedLeft : G →* binaryIndexedProduct (G := G) (H := H) :=
  Monoid.CoprodI.of (M := binaryFamily G H) (i := false)
def indexedRight : H →* binaryIndexedProduct (G := G) (H := H) :=
  Monoid.CoprodI.of (M := binaryFamily G H) (i := true)
def binaryToIndexed : G ∗ H →* binaryIndexedProduct (G := G) (H := H) :=
  Monoid.Coprod.lift (indexedLeft (G := G) (H := H))
    (indexedRight (G := G) (H := H))
def indexedToBinaryFamily :
    (b : Bool) → binaryFamily G H b →* G ∗ H
  | false => Monoid.Coprod.inl
  | true => Monoid.Coprod.inr
def indexedToBinary : binaryIndexedProduct (G := G) (H := H) →* G ∗ H :=
  Monoid.CoprodI.lift (M := binaryFamily G H)
    (indexedToBinaryFamily (G := G) (H := H))
@[simp] theorem binaryToIndexed_inl (g : G) :
    binaryToIndexed (G := G) (H := H) (Monoid.Coprod.inl g) = indexedLeft g := by
  rfl
@[simp] theorem binaryToIndexed_inr (h : H) :
    binaryToIndexed (G := G) (H := H) (Monoid.Coprod.inr h) = indexedRight h := by
  rfl
@[simp] theorem indexedToBinary_left (g : G) :
    indexedToBinary (G := G) (H := H) (indexedLeft g) = Monoid.Coprod.inl g := by
  change (Monoid.CoprodI.lift (M := binaryFamily G H)
      (indexedToBinaryFamily (G := G) (H := H)))
      (Monoid.CoprodI.of (M := binaryFamily G H) (i := false) g) =
        Monoid.Coprod.inl g
  erw [Monoid.CoprodI.lift_of]
@[simp] theorem indexedToBinary_right (h : H) :
    indexedToBinary (G := G) (H := H) (indexedRight h) = Monoid.Coprod.inr h := by
  change (Monoid.CoprodI.lift (M := binaryFamily G H)
      (indexedToBinaryFamily (G := G) (H := H)))
      (Monoid.CoprodI.of (M := binaryFamily G H) (i := true) h) =
        Monoid.Coprod.inr h
  erw [Monoid.CoprodI.lift_of]
theorem indexedToBinary_comp_binaryToIndexed :
    (indexedToBinary (G := G) (H := H)).comp
        (binaryToIndexed (G := G) (H := H)) = MonoidHom.id _ := by
  apply Monoid.Coprod.hom_ext
  · ext g
    change indexedToBinary (binaryToIndexed (Monoid.Coprod.inl g)) =
      Monoid.Coprod.inl g
    rw [binaryToIndexed_inl, indexedToBinary_left]
  · ext h
    change indexedToBinary (binaryToIndexed (Monoid.Coprod.inr h)) =
      Monoid.Coprod.inr h
    rw [binaryToIndexed_inr, indexedToBinary_right]
theorem binaryToIndexed_comp_indexedToBinary :
    (binaryToIndexed (G := G) (H := H)).comp
        (indexedToBinary (G := G) (H := H)) = MonoidHom.id _ := by
  classical
  apply Monoid.CoprodI.ext_hom
  intro b
  cases b
  · ext g
    change G at g
    change binaryToIndexed (indexedToBinary (indexedLeft g)) = indexedLeft g
    rw [indexedToBinary_left, binaryToIndexed_inl]
  · ext h
    change H at h
    change binaryToIndexed (indexedToBinary (indexedRight h)) = indexedRight h
    rw [indexedToBinary_right, binaryToIndexed_inr]
def binaryIndexedEquiv : (G ∗ H) ≃* binaryIndexedProduct (G := G) (H := H) :=
  { toFun := binaryToIndexed
    invFun := indexedToBinary
    left_inv := by
      intro x
      have h := congrArg (fun f : (G ∗ H) →* G ∗ H => f x)
        (indexedToBinary_comp_binaryToIndexed (G := G) (H := H))
      exact h
    right_inv := by
      intro x
      have h := congrArg (fun f : binaryIndexedProduct (G := G) (H := H) →*
          binaryIndexedProduct (G := G) (H := H) => f x)
        (binaryToIndexed_comp_indexedToBinary (G := G) (H := H))
      exact h
    map_mul' := map_mul binaryToIndexed }
def binaryReducedWord (x : G ∗ H) :
    Monoid.CoprodI.Word (binaryFamily G H) := by
  classical
  exact Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
    (binaryToIndexed x)
@[simp] theorem binaryReducedWord_one :
    binaryReducedWord (G := G) (H := H) (1 : G ∗ H) =
      Monoid.CoprodI.Word.empty := by
  classical
  simp [binaryReducedWord, Monoid.CoprodI.Word.equiv]
def binaryLetterToIndexed : Sum G H → binaryIndexedProduct (G := G) (H := H)
  | Sum.inl g => indexedLeft g
  | Sum.inr h => indexedRight h
def factorWordInv : Sum G H → Sum G H
  | Sum.inl g => Sum.inl g⁻¹
  | Sum.inr h => Sum.inr h⁻¹
@[simp] theorem factorWordInv_factorWordInv (a : Sum G H) :
    factorWordInv (factorWordInv (G := G) (H := H) a) = a := by
  cases a <;> simp [factorWordInv]
@[simp] theorem separatedMap_factorWordInv (a : Sum G H) :
    separatedMap (factorWordInv (G := G) (H := H) a) =
      (separatedMap (G := G) (H := H) a)⁻¹ := by
  cases a <;> rfl
def binaryReducedLength (x : G ∗ H) : ℕ :=
  (binaryReducedWord (G := G) (H := H) x).toList.length
@[simp] theorem binaryToIndexed_separatedMap (a : Sum G H) :
    binaryToIndexed (G := G) (H := H) (separatedMap a) =
      binaryLetterToIndexed (G := G) (H := H) a := by
  cases a <;> simp [separatedMap, binaryLetterToIndexed]
def binarySigmaToSum : Sigma (binaryFamily G H) → Sum G H
  | ⟨false, g⟩ => Sum.inl g
  | ⟨true, h⟩ => Sum.inr h
@[simp] theorem binaryLetterToIndexed_sigma (z : Sigma (binaryFamily G H)) :
    binaryLetterToIndexed (G := G) (H := H) (binarySigmaToSum z) =
      Monoid.CoprodI.of z.2 := by
  cases z with
  | mk b z =>
      cases b <;> rfl
def binaryReducedLetters (x : G ∗ H) : List (Sum G H) :=
  (binaryReducedWord (G := G) (H := H) x).toList.map binarySigmaToSum
def binarySumIndex : Sum G H → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true
@[simp] theorem binarySumIndex_inl (g : G) :
    binarySumIndex (G := G) (H := H) (Sum.inl g) = false := rfl
@[simp] theorem binarySumIndex_inr (h : H) :
    binarySumIndex (G := G) (H := H) (Sum.inr h) = true := rfl
@[simp] theorem binarySumIndex_factorWordInv (a : Sum G H) :
    binarySumIndex (factorWordInv (G := G) (H := H) a) =
      binarySumIndex a := by
  cases a <;> rfl
@[simp] theorem binarySumIndex_sigma (z : Sigma (binaryFamily G H)) :
    binarySumIndex (G := G) (H := H) (binarySigmaToSum z) = z.1 := by
  cases z with
  | mk b z => cases b <;> rfl
def sumToSigma : Sum G H → Sigma (binaryFamily G H)
  | Sum.inl g => ⟨false, g⟩
  | Sum.inr h => ⟨true, h⟩
@[simp] theorem binarySigmaToSum_sumToSigma (a : Sum G H) :
    binarySigmaToSum (G := G) (H := H) (sumToSigma (G := G) (H := H) a) = a := by
  cases a <;> rfl
@[simp] theorem sumToSigma_snd_inl (g : G) :
    (sumToSigma (G := G) (H := H) (Sum.inl g)).2 = g := rfl
@[simp] theorem sumToSigma_snd_inr (h : H) :
    (sumToSigma (G := G) (H := H) (Sum.inr h)).2 = h := rfl
@[simp] theorem sumToSigma_fst (a : Sum G H) :
    (sumToSigma (G := G) (H := H) a).1 =
      binarySumIndex (G := G) (H := H) a := by
  cases a <;> rfl
def tupleFactorLength {n : ℕ} (x : Fin n → G ∗ H) : ℕ :=
  ∑ i, factorWordLength (x i)
def NielsenMinimal {n : ℕ} (x : Fin n → G ∗ H) : Prop :=
  ∀ y, NielsenEquivalent x y → tupleFactorLength x ≤ tupleFactorLength y
def NielsenReduced {n : ℕ} (x : Fin n → G ∗ H) : Prop :=
  ∀ i j, i ≠ j →
    factorWordLength (x i) ≤ factorWordLength (x i * x j) ∧
      factorWordLength (x i) ≤ factorWordLength (x i * (x j)⁻¹) ∧
      factorWordLength (x i) ≤ factorWordLength (x j * x i)
def NielsenLengthRepresented {n : ℕ} (x : Fin n → G ∗ H) (k : ℕ) : Prop :=
  ∃ y, NielsenEquivalent x y ∧ tupleFactorLength y = k
noncomputable def nielsenMinLength {n : ℕ} (x : Fin n → G ∗ H) : ℕ := by
  classical
  exact Nat.find (show ∃ k, NielsenLengthRepresented x k from
    ⟨tupleFactorLength x, x, Relation.ReflTransGen.refl, rfl⟩)
end GeneralGrushko
end MarshallHall


