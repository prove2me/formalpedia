-- Prove2me | Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
-- name    : MarshallHall_GrushkoRose
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:18:54.901504+00:00
-- url     : https://prove2.me/theorems/da805d14-9801-5c80-821a-e03fe5e2064d
-- title:
--   Grushko Rose
-- statement:
--   Definitions and structural lemmas for Grushko Rose, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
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
open Function Monoid.Coprod Quiver
noncomputable section
namespace MarshallHall
namespace GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
def RoseVertex {n : ℕ} (w : Fin n → List (Sum G H)) :=
  Option (Σ i : Fin n, Fin ((w i).length - 1))
def rosePosition {n : ℕ} (w : Fin n → List (Sum G H))
    (i : Fin n) (k : Fin ((w i).length + 1)) : RoseVertex w :=
  if h0 : k.val = 0 then none
  else if hlast : k.val = (w i).length then none
  else some ⟨i, ⟨k.val - 1, by omega⟩⟩
@[simp] theorem rosePosition_zero {n : ℕ} (w : Fin n → List (Sum G H))
    (i : Fin n) :
    rosePosition w i ⟨0, by omega⟩ = none := by
  unfold rosePosition
  exact dif_pos rfl
@[simp] theorem rosePosition_last {n : ℕ} (w : Fin n → List (Sum G H))
    (i : Fin n) :
    rosePosition w i ⟨(w i).length, by omega⟩ = none := by
  unfold rosePosition
  by_cases h0 : (w i).length = 0
  · exact dif_pos h0
  · erw [dif_neg h0, dif_pos rfl]
@[simp] theorem rosePosition_interior {n : ℕ} (w : Fin n → List (Sum G H))
    (i : Fin n) (k : Fin ((w i).length - 1)) :
    rosePosition w i ⟨k.val + 1, by omega⟩ = some ⟨i, k⟩ := by
  have hk0 : (⟨k.val + 1, by omega⟩ : Fin ((w i).length + 1)).val ≠ 0 := by
    dsimp; omega
  have hkl : (⟨k.val + 1, by omega⟩ : Fin ((w i).length + 1)).val ≠ (w i).length := by
    dsimp; have := k.isLt; omega
  unfold rosePosition
  erw [dif_neg hk0, dif_neg hkl]
  exact congrArg some (congrArg (Sigma.mk i) (Fin.ext (by dsimp)))
structure RoseEdge {n : ℕ} (w : Fin n → List (Sum G H)) where
  i : Fin n
  k : Fin (w i).length
  forward : Bool
def RoseEdge.flip {n : ℕ} {w : Fin n → List (Sum G H)} :
    RoseEdge w → RoseEdge w
  | ⟨i, k, true⟩ => ⟨i, k, false⟩
  | ⟨i, k, false⟩ => ⟨i, k, true⟩
def roseEdgeSource {n : ℕ} {w : Fin n → List (Sum G H)} :
    RoseEdge w → RoseVertex w
  | ⟨i, k, true⟩ => rosePosition w i ⟨k.val, by omega⟩
  | ⟨i, k, false⟩ => rosePosition w i ⟨k.val + 1, by omega⟩
def roseEdgeTarget {n : ℕ} {w : Fin n → List (Sum G H)} :
    RoseEdge w → RoseVertex w
  | ⟨i, k, true⟩ => rosePosition w i ⟨k.val + 1, by omega⟩
  | ⟨i, k, false⟩ => rosePosition w i ⟨k.val, by omega⟩
theorem roseEdgeSource_flip {n : ℕ} {w : Fin n → List (Sum G H)}
    (e : RoseEdge w) :
    roseEdgeSource (RoseEdge.flip e) = roseEdgeTarget e := by
  cases e with
  | mk i k forward =>
      cases forward <;> rfl
theorem roseEdgeTarget_flip {n : ℕ} {w : Fin n → List (Sum G H)}
    (e : RoseEdge w) :
    roseEdgeTarget (RoseEdge.flip e) = roseEdgeSource e := by
  cases e with
  | mk i k forward =>
      cases forward <;> rfl
def roseEdgeLabel {n : ℕ} {w : Fin n → List (Sum G H)} :
    RoseEdge w → Sum G H
  | ⟨i, k, true⟩ => (w i).get k
  | ⟨i, k, false⟩ => factorWordInv ((w i).get k)
instance roseQuiver {n : ℕ} (w : Fin n → List (Sum G H)) :
    Quiver (RoseVertex w) where
  Hom a b := {e : RoseEdge w // roseEdgeSource e = a ∧ roseEdgeTarget e = b}
def roseReverseArrow {n : ℕ} {w : Fin n → List (Sum G H)}
    {a b : RoseVertex w} (e : a ⟶ b) : b ⟶ a :=
  ⟨RoseEdge.flip e.1, by rw [roseEdgeSource_flip, e.2.2],
    by rw [roseEdgeTarget_flip, e.2.1]⟩
instance roseHasReverse {n : ℕ} (w : Fin n → List (Sum G H)) :
    HasInvolutiveReverse (RoseVertex w) where
  reverse' := fun {_ _} e => roseReverseArrow (G := G) (H := H) e
  inv' := by
    intro a b e
    apply Subtype.ext
    change RoseEdge.flip (RoseEdge.flip e.1) = e.1
    cases e.1 with
    | mk i k forward =>
        cases forward <;> rfl
def roseLabelling {n : ℕ} (w : Fin n → List (Sum G H)) :
    BinaryLabelling (G := G) (H := H) (V := RoseVertex w) where
  label := fun e => roseEdgeLabel e.1
  reverse_label := by
    intro a b e
    change roseEdgeLabel (RoseEdge.flip e.1) =
      factorWordInv (roseEdgeLabel e.1)
    cases e.1 with
    | mk i k forward =>
        cases forward
        · simpa [roseEdgeLabel, RoseEdge.flip, factorWordInv] using
            (factorWordInv_factorWordInv
              (G := G) (H := H) ((w i).get k)).symm
        · rfl
def roseForwardArrow {n : ℕ} (w : Fin n → List (Sum G H))
    (i : Fin n) (k : Fin (w i).length) :
    rosePosition w i ⟨k.val, by omega⟩ ⟶
      rosePosition w i ⟨k.val + 1, by omega⟩ :=
  ⟨⟨i, k, true⟩, rfl, rfl⟩
def roseForwardPathAux {n : ℕ} (w : Fin n → List (Sum G H))
    (i : Fin n) : ∀ (k : ℕ) (_hk : k ≤ (w i).length),
      @Quiver.Path (RoseVertex w) (roseQuiver w)
        none (rosePosition w i ⟨k, by omega⟩)
  | 0, hk => Path.nil
  | k + 1, hk =>
      let p := roseForwardPathAux w i k (by omega)
      let e := roseForwardArrow w i ⟨k, by omega⟩
      p.cons e
def roseForwardPath {n : ℕ} (w : Fin n → List (Sum G H)) (i : Fin n) :
    @Quiver.Path (RoseVertex w) (roseQuiver w)
      (none : RoseVertex w) (none : RoseVertex w) :=
  (roseForwardPathAux w i (w i).length (le_rfl)).cast rfl
    (rosePosition_last w i)
noncomputable instance roseVertexFintype {n : ℕ} (w : Fin n → List (Sum G H)) :
    Fintype (RoseVertex w) := by
  dsimp [RoseVertex]
  infer_instance
def roseMarkedGraph {n : ℕ} (w : Fin n → List (Sum G H)) :
    MarkedBinaryGraph (G := G) (H := H) (V := RoseVertex w) n :=
  { base := none
    labeling := roseLabelling w
    loops := roseForwardPath w }
def reducedTupleRose {n : ℕ} (x : Fin n → G ∗ H) :
    MarkedBinaryGraph (G := G) (H := H)
      (V := RoseVertex (fun i => binaryReducedLetters (x i))) n :=
  roseMarkedGraph (fun i => binaryReducedLetters (x i))
end GeneralGrushko
end MarshallHall


