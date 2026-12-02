-- Prove2me | Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
-- name    : MarshallHall_GrushkoRemove
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:23:05.73533+00:00
-- url     : https://prove2.me/theorems/80426282-c997-5191-87f5-24741504ed58
-- title:
--   Grushko Remove
-- statement:
--   Definitions and structural lemmas for Grushko Remove, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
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
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
def factorMul (x y : Sum G H) : Sum G H := by
  cases x with
  | inl x =>
      cases y with
      | inl y => exact Sum.inl (x * y)
      | inr y => exact Sum.inl 1
  | inr x =>
      cases y with
      | inl y => exact Sum.inl 1
      | inr y => exact Sum.inr (x * y)
@[simp] theorem binarySumIndex_factorMul (x y : Sum G H)
    (hxy : binarySumIndex (G := G) (H := H) x =
      binarySumIndex (G := G) (H := H) y) :
    binarySumIndex (G := G) (H := H) (factorMul x y) =
      binarySumIndex (G := G) (H := H) x := by
  cases x with
  | inl x =>
      cases y with
      | inl y => simp [factorMul]
      | inr y => cases hxy
  | inr x =>
      cases y with
      | inl y => cases hxy
      | inr y => simp [factorMul]
theorem factorMul_reverse_both (x y : Sum G H)
    (hxy : binarySumIndex (G := G) (H := H) x =
      binarySumIndex (G := G) (H := H) y) :
    factorMul (factorMul (factorWordInv x) (factorWordInv y)) x =
      factorWordInv (factorMul (factorMul (factorWordInv x) y) x) := by
  cases x <;> cases y <;> simp_all [factorMul, factorWordInv, mul_assoc]
theorem factorMul_reverse_source (x y : Sum G H)
    (hxy : binarySumIndex (G := G) (H := H) x =
      binarySumIndex (G := G) (H := H) y) :
    factorMul (factorWordInv x) (factorWordInv y) =
      factorWordInv (factorMul y x) := by
  cases x <;> cases y <;> simp_all [factorMul, factorWordInv, mul_assoc]
theorem factorMul_reverse_target (x y : Sum G H)
    (hxy : binarySumIndex (G := G) (H := H) x =
      binarySumIndex (G := G) (H := H) y) :
    factorMul (factorWordInv y) x =
      factorWordInv (factorMul (factorWordInv x) y) := by
  cases x <;> cases y <;> simp_all [factorMul, factorWordInv, mul_assoc]
def RemovedVertex (v : V) := {x : V // x ≠ v}
noncomputable instance removedVertexFintype (v : V) :
    Fintype (RemovedVertex (V := V) v) := by
  classical
  dsimp [RemovedVertex]
  infer_instance
abbrev RemovedEdge (e₀ : AllArrow (V := V)) :=
  deletedEdge (AllArrow (V := V)) e₀ (allArrowReverse e₀)
noncomputable instance removedEdgeFintype (e₀ : AllArrow (V := V)) :
    Fintype (RemovedEdge (V := V) e₀) := by
  dsimp [RemovedEdge]
  infer_instance
def removeAnchorTarget {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) : RemovedVertex v :=
  ⟨allArrowTarget e₀, by simpa [ha] using hn⟩
def removeEndpoint {v : V} (w : RemovedVertex v) (x : V) :
    RemovedVertex v := by
  classical
  exact if hx : x = v then w else ⟨x, hx⟩
@[simp] theorem removeEndpoint_eq_of_ne {v : V}
    (w : RemovedVertex v) {x : V} (hx : x ≠ v) :
    removeEndpoint w x = ⟨x, hx⟩ := by
  dsimp [RemovedVertex, removeEndpoint]
  exact dif_neg hx
@[simp] theorem removeEndpoint_eq_anchor {v : V}
    (w : RemovedVertex v) : removeEndpoint w v = w := by
  simp [removeEndpoint]
def removeEdgeSource {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    (e : RemovedEdge (V := V) e₀) : RemovedVertex v :=
  removeEndpoint (removeAnchorTarget e₀ ha hn) (allArrowSource e.1)
def removeEdgeTarget {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    (e : RemovedEdge (V := V) e₀) : RemovedVertex v :=
  removeEndpoint (removeAnchorTarget e₀ ha hn) (allArrowTarget e.1)
@[reducible] def removeQuiver {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v) :
    Quiver (RemovedVertex v) where
  Hom x y := {e : RemovedEdge (V := V) e₀ //
    removeEdgeSource e₀ ha hn e = x ∧ removeEdgeTarget e₀ ha hn e = y}
noncomputable def removeQuiverHomFintype {v : V}
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (x y : RemovedVertex v) :
    Fintype (@Quiver.Hom (RemovedVertex v) (removeQuiver e₀ ha hn) x y) := by
  classical
  change Fintype {e : RemovedEdge (V := V) e₀ //
    removeEdgeSource e₀ ha hn e = x ∧ removeEdgeTarget e₀ ha hn e = y}
  infer_instance
def removeEdgeReverse {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    (e : RemovedEdge (V := V) e₀) : RemovedEdge (V := V) e₀ := by
  refine ⟨allArrowReverse e.1, ?_, ?_⟩
  · intro h
    apply e.2.2
    calc
      e.1 = allArrowReverse (allArrowReverse e.1) :=
        (allArrowReverse_reverse e.1).symm
      _ = allArrowReverse e₀ := congrArg (allArrowReverse (V := V)) h
  · intro h
    apply e.2.1
    simpa using congrArg (allArrowReverse (V := V)) h
theorem removeEdgeReverse_reverse {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    (e : RemovedEdge (V := V) e₀) :
    removeEdgeReverse e₀ ha hn (removeEdgeReverse e₀ ha hn e) = e := by
  apply Subtype.ext
  simp [removeEdgeReverse]
def removeReverseArrow {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x y : RemovedVertex v}
    (e : @Quiver.Hom (RemovedVertex v) (removeQuiver e₀ ha hn) x y) :
    @Quiver.Hom (RemovedVertex v) (removeQuiver e₀ ha hn) y x := by
  refine ⟨removeEdgeReverse e₀ ha hn e.1, ?_, ?_⟩
  · change removeEndpoint (removeAnchorTarget e₀ ha hn)
        (allArrowSource (allArrowReverse e.1.1)) = y
    rw [allArrowSource_reverse]
    exact e.2.2
  · change removeEndpoint (removeAnchorTarget e₀ ha hn)
        (allArrowTarget (allArrowReverse e.1.1)) = x
    rw [allArrowTarget_reverse]
    exact e.2.1
def removeHasReverse {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v) :
    @Quiver.HasInvolutiveReverse (RemovedVertex v)
      (removeQuiver e₀ ha hn) :=
  @Quiver.HasInvolutiveReverse.mk
    (RemovedVertex v) (removeQuiver e₀ ha hn)
    (@Quiver.HasReverse.mk
      (RemovedVertex v) (removeQuiver e₀ ha hn)
      (fun {x y} e => removeReverseArrow e₀ ha hn e))
    (by
      intro x y e
      apply Subtype.ext
      exact removeEdgeReverse_reverse e₀ ha hn e.1)
noncomputable instance removedAllArrowFintype {v : V}
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) :
    Fintype (@AllArrow (RemovedVertex v) (removeQuiver e₀ ha hn)) := by
  letI : Quiver (RemovedVertex v) := removeQuiver e₀ ha hn
  letI (x y : RemovedVertex v) :
      Fintype (@Quiver.Hom (RemovedVertex v)
        (removeQuiver e₀ ha hn) x y) :=
    removeQuiverHomFintype e₀ ha hn x y
  exact allArrowFintype
def removeAllArrowEquivEdge {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v) :
    @AllArrow (RemovedVertex v) (removeQuiver e₀ ha hn) ≃
      RemovedEdge (V := V) e₀ :=
  { toFun := fun e => e.2.2.1
    invFun := fun e =>
      ⟨removeEdgeSource e₀ ha hn e, removeEdgeTarget e₀ ha hn e,
        ⟨e, rfl, rfl⟩⟩
    left_inv := by
      intro e
      cases e with
      | mk a be =>
          cases be with
          | mk b he =>
              cases he with
              | mk edge h =>
                  cases h.1
                  cases h.2
                  rfl
    right_inv := by
      intro e
      rfl }
def MonochromaticVertex (L : BinaryLabelling (G := G) (H := H) (V := V))
    (v : V) (color : Bool) : Prop :=
  ∀ e : AllArrow (V := V),
    allArrowSource e = v ∨ allArrowTarget e = v →
      binarySumIndex (G := G) (H := H) (allArrowLabel L e) = color
def removeEdgeLabel {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    (e : RemovedEdge (V := V) e₀) : Sum G H := by
  let g₀ := allArrowLabel L e₀
  let l := allArrowLabel L e.1
  have hg : binarySumIndex (G := G) (H := H) g₀ = color := by
    exact hmono e₀ (Or.inl ha)
  by_cases hs : allArrowSource e.1 = v
  · have hl : binarySumIndex (G := G) (H := H) l = color :=
      hmono e.1 (Or.inl hs)
    by_cases ht : allArrowTarget e.1 = v
    · exact factorMul (factorMul (factorWordInv g₀) l) g₀
    · exact factorMul (factorWordInv g₀) l
  · by_cases ht : allArrowTarget e.1 = v
    · have hl : binarySumIndex (G := G) (H := H) l = color :=
        hmono e.1 (Or.inr ht)
      exact factorMul l g₀
    · exact l
theorem removeEdgeLabel_eq_source_target {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    (e : RemovedEdge (V := V) e₀)
    (hs : allArrowSource e.1 = v) (ht : allArrowTarget e.1 = v) :
    removeEdgeLabel L e₀ ha hn color hmono e =
      factorMul (factorMul (factorWordInv (allArrowLabel L e₀))
        (allArrowLabel L e.1)) (allArrowLabel L e₀) := by
  simp [removeEdgeLabel, hs, ht]
theorem removeEdgeLabel_eq_source_only {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    (e : RemovedEdge (V := V) e₀)
    (hs : allArrowSource e.1 = v) (ht : allArrowTarget e.1 ≠ v) :
    removeEdgeLabel L e₀ ha hn color hmono e =
      factorMul (factorWordInv (allArrowLabel L e₀))
        (allArrowLabel L e.1) := by
  simp [removeEdgeLabel, hs, ht]
theorem removeEdgeLabel_eq_target_only {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    (e : RemovedEdge (V := V) e₀)
    (hs : allArrowSource e.1 ≠ v) (ht : allArrowTarget e.1 = v) :
    removeEdgeLabel L e₀ ha hn color hmono e =
      factorMul (allArrowLabel L e.1) (allArrowLabel L e₀) := by
  simp [removeEdgeLabel, hs, ht]
theorem removeEdgeLabel_eq_neither {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    (e : RemovedEdge (V := V) e₀)
    (hs : allArrowSource e.1 ≠ v) (ht : allArrowTarget e.1 ≠ v) :
    removeEdgeLabel L e₀ ha hn color hmono e = allArrowLabel L e.1 := by
  simp [removeEdgeLabel, hs, ht]
theorem removeEdgeLabel_reverse {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    (e : RemovedEdge (V := V) e₀) :
    removeEdgeLabel L e₀ ha hn color hmono
        (removeEdgeReverse e₀ ha hn e) =
      factorWordInv (removeEdgeLabel L e₀ ha hn color hmono e) := by
  classical
  let g₀ := allArrowLabel L e₀
  let l := allArrowLabel L e.1
  have hg : binarySumIndex (G := G) (H := H) g₀ = color := by
    exact hmono e₀ (Or.inl ha)
  have hlabelr : allArrowLabel L (allArrowReverse e.1) =
      factorWordInv (allArrowLabel L e.1) := by
    change L.label (Quiver.reverse (allArrowHom e.1)) =
      factorWordInv (L.label (allArrowHom e.1))
    exact L.reverse_label (allArrowHom e.1)
  by_cases hs : allArrowSource e.1 = v
  · have hl : binarySumIndex (G := G) (H := H) l = color :=
      hmono e.1 (Or.inl hs)
    by_cases ht : allArrowTarget e.1 = v
    · have hs' : allArrowSource (removeEdgeReverse e₀ ha hn e).1 = v := by
        simpa [removeEdgeReverse, allArrowSource_reverse] using ht
      have ht' : allArrowTarget (removeEdgeReverse e₀ ha hn e).1 = v := by
        simpa [removeEdgeReverse, allArrowTarget_reverse] using hs
      rw [removeEdgeLabel_eq_source_target L e₀ ha hn color hmono
        (removeEdgeReverse e₀ ha hn e) hs' ht']
      rw [removeEdgeLabel_eq_source_target L e₀ ha hn color hmono e hs ht]
      change factorMul (factorMul (factorWordInv g₀)
          (allArrowLabel L (allArrowReverse e.1))) g₀ =
        factorWordInv (factorMul (factorMul (factorWordInv g₀) l) g₀)
      rw [hlabelr]
      apply factorMul_reverse_both
      rw [hg, hl]
    · have hs' : allArrowSource (removeEdgeReverse e₀ ha hn e).1 ≠ v := by
        simpa [removeEdgeReverse, allArrowSource_reverse] using ht
      have ht' : allArrowTarget (removeEdgeReverse e₀ ha hn e).1 = v := by
        simpa [removeEdgeReverse, allArrowTarget_reverse] using hs
      rw [removeEdgeLabel_eq_target_only L e₀ ha hn color hmono
        (removeEdgeReverse e₀ ha hn e) hs' ht']
      rw [removeEdgeLabel_eq_source_only L e₀ ha hn color hmono e hs ht]
      change factorMul (allArrowLabel L (allArrowReverse e.1)) g₀ =
        factorWordInv (factorMul (factorWordInv g₀) l)
      rw [hlabelr]
      apply factorMul_reverse_target
      rw [hg, hl]
  · by_cases ht : allArrowTarget e.1 = v
    · have hl : binarySumIndex (G := G) (H := H) l = color :=
        hmono e.1 (Or.inr ht)
      have hs' : allArrowSource (removeEdgeReverse e₀ ha hn e).1 = v := by
        simpa [removeEdgeReverse, allArrowSource_reverse] using ht
      have ht' : allArrowTarget (removeEdgeReverse e₀ ha hn e).1 ≠ v := by
        simpa [removeEdgeReverse, allArrowTarget_reverse] using hs
      rw [removeEdgeLabel_eq_source_only L e₀ ha hn color hmono
        (removeEdgeReverse e₀ ha hn e) hs' ht']
      rw [removeEdgeLabel_eq_target_only L e₀ ha hn color hmono e hs ht]
      change factorMul (factorWordInv g₀)
          (allArrowLabel L (allArrowReverse e.1)) =
        factorWordInv (factorMul l g₀)
      rw [hlabelr]
      apply factorMul_reverse_source
      rw [hg, hl]
    · have hs' : allArrowSource (removeEdgeReverse e₀ ha hn e).1 ≠ v := by
        simpa [removeEdgeReverse, allArrowSource_reverse] using ht
      have ht' : allArrowTarget (removeEdgeReverse e₀ ha hn e).1 ≠ v := by
        simpa [removeEdgeReverse, allArrowTarget_reverse] using hs
      rw [removeEdgeLabel_eq_neither L e₀ ha hn color hmono
        (removeEdgeReverse e₀ ha hn e) hs' ht']
      rw [removeEdgeLabel_eq_neither L e₀ ha hn color hmono e hs ht]
      change allArrowLabel L (allArrowReverse e.1) = factorWordInv l
      exact hlabelr
def removeLabelling {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color) :
    @BinaryLabelling G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn) := by
  exact @BinaryLabelling.mk G H (RemovedVertex v) _ _
    (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
    (fun {x y} e => removeEdgeLabel L e₀ ha hn color hmono e.1)
    (by
      intro x y e
      exact removeEdgeLabel_reverse L e₀ ha hn color hmono e.1)
def removeEdgeOf {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x y : V} (e : x ⟶ y)
    (he₀ : allArrowOf e ≠ e₀)
    (her : allArrowOf e ≠ allArrowReverse e₀) :
    @Quiver.Hom (RemovedVertex v) (removeQuiver e₀ ha hn)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) x)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) y) :=
  ⟨⟨allArrowOf e, he₀, her⟩, rfl, rfl⟩
def removeDeletedPath_forward {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x y : V} (e : x ⟶ y)
    (h : allArrowOf e = e₀) :
    @Quiver.Path (RemovedVertex v) (removeQuiver e₀ ha hn)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) x)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) y) := by
  classical
  have hcontract :
      removeEndpoint (removeAnchorTarget e₀ ha hn) (allArrowSource e₀) =
        removeEndpoint (removeAnchorTarget e₀ ha hn) (allArrowTarget e₀) := by
    rw [ha, removeEndpoint_eq_anchor, removeEndpoint_eq_of_ne _ hn]
    rfl
  have hs : x = allArrowSource e₀ := congrArg allArrowSource h
  have ht : y = allArrowTarget e₀ := congrArg allArrowTarget h
  exact @Quiver.Path.cast (RemovedVertex v) (removeQuiver e₀ ha hn)
    _ _ _ _ rfl (by rw [ht, hs, hcontract])
    (@Quiver.Path.nil (RemovedVertex v) (removeQuiver e₀ ha hn)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) x))
def removeDeletedPath_backward {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x y : V} (e : x ⟶ y)
    (h : allArrowOf e = allArrowReverse e₀) :
    @Quiver.Path (RemovedVertex v) (removeQuiver e₀ ha hn)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) x)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) y) := by
  classical
  have hcontract :
      removeEndpoint (removeAnchorTarget e₀ ha hn) (allArrowSource e₀) =
        removeEndpoint (removeAnchorTarget e₀ ha hn) (allArrowTarget e₀) := by
    rw [ha, removeEndpoint_eq_anchor, removeEndpoint_eq_of_ne _ hn]
    rfl
  have hs : x = allArrowTarget e₀ := by
    calc
      x = allArrowSource (allArrowReverse e₀) := congrArg allArrowSource h
      _ = allArrowTarget e₀ := by simp
  have ht : y = allArrowSource e₀ := by
    calc
      y = allArrowTarget (allArrowReverse e₀) := congrArg allArrowTarget h
      _ = allArrowSource e₀ := by simp
  exact @Quiver.Path.cast (RemovedVertex v) (removeQuiver e₀ ha hn)
    _ _ _ _ rfl (by rw [ht, hs, hcontract, eq_comm])
    (@Quiver.Path.nil (RemovedVertex v) (removeQuiver e₀ ha hn)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) x))
def removeDeletedPath {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x y : V} (e : x ⟶ y)
    (h : allArrowOf e = e₀ ∨ allArrowOf e = allArrowReverse e₀) :
    @Quiver.Path (RemovedVertex v) (removeQuiver e₀ ha hn)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) x)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) y) := by
  classical
  by_cases he₀ : allArrowOf e = e₀
  · exact removeDeletedPath_forward e₀ ha hn e he₀
  · exact removeDeletedPath_backward e₀ ha hn e (h.resolve_left he₀)
def removeEdgePath {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x y : V} (e : x ⟶ y) :
    @Quiver.Path (RemovedVertex v) (removeQuiver e₀ ha hn)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) x)
      (removeEndpoint (removeAnchorTarget e₀ ha hn) y) := by
  classical
  by_cases he₀ : allArrowOf e = e₀
  · exact removeDeletedPath e₀ ha hn e (Or.inl he₀)
  by_cases her : allArrowOf e = allArrowReverse e₀
  · exact removeDeletedPath e₀ ha hn e (Or.inr her)
  · exact @Quiver.Hom.toPath (RemovedVertex v) (removeQuiver e₀ ha hn)
      _ _ (removeEdgeOf e₀ ha hn e he₀ her)
def removePath {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v) :
    ∀ {x y : V},
      @Quiver.Path V qV x y →
      @Quiver.Path (RemovedVertex v) (removeQuiver e₀ ha hn)
        (removeEndpoint (removeAnchorTarget e₀ ha hn) x)
        (removeEndpoint (removeAnchorTarget e₀ ha hn) y)
  | _, _, Path.nil =>
      @Quiver.Path.nil (RemovedVertex v) (removeQuiver e₀ ha hn) _
  | _, _, Path.cons p e =>
      @Quiver.Path.comp (RemovedVertex v) (removeQuiver e₀ ha hn) _ _ _
        (removePath e₀ ha hn p)
        (removeEdgePath e₀ ha hn e)
def removePotential {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool) (x : V) : G ∗ H :=
  by
    classical
    exact if x = v then separatedMap (allArrowLabel L e₀) else 1
def removeVertexMap {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    (x : Symmetrify V) : Symmetrify (RemovedVertex v) :=
  removeEndpoint (removeAnchorTarget e₀ ha hn) (show V from x)
def removeSymmEdgePath {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V)
      (@Quiver.symmetrifyQuiver V qV) x y) :
    @Quiver.Path (Symmetrify (RemovedVertex v))
      (@Quiver.symmetrifyQuiver (RemovedVertex v)
        (removeQuiver e₀ ha hn))
      (removeVertexMap e₀ ha hn x) (removeVertexMap e₀ ha hn y) := by
  cases e with
  | inl f =>
      exact @Prefunctor.mapPath (RemovedVertex v) (removeQuiver e₀ ha hn)
        (Symmetrify (RemovedVertex v))
        (@Quiver.symmetrifyQuiver (RemovedVertex v)
          (removeQuiver e₀ ha hn))
        (@Quiver.Symmetrify.of (RemovedVertex v)
          (removeQuiver e₀ ha hn)) _ _ (removeEdgePath e₀ ha hn f)
  | inr f =>
      exact @Prefunctor.mapPath (RemovedVertex v) (removeQuiver e₀ ha hn)
        (Symmetrify (RemovedVertex v))
        (@Quiver.symmetrifyQuiver (RemovedVertex v)
          (removeQuiver e₀ ha hn))
        (@Quiver.Symmetrify.of (RemovedVertex v)
          (removeQuiver e₀ ha hn)) _ _
        (removeEdgePath e₀ ha hn (Quiver.reverse f))
def removeSymmPath {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v) :
    ∀ {x y : Symmetrify V},
      @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y →
      @Quiver.Path (Symmetrify (RemovedVertex v))
        (@Quiver.symmetrifyQuiver (RemovedVertex v)
          (removeQuiver e₀ ha hn))
        (removeVertexMap e₀ ha hn x) (removeVertexMap e₀ ha hn y)
  | _, _, Path.nil =>
      @Quiver.Path.nil (Symmetrify (RemovedVertex v))
        (@Quiver.symmetrifyQuiver (RemovedVertex v)
          (removeQuiver e₀ ha hn)) _
  | _, _, Path.cons p e =>
      @Quiver.Path.comp (Symmetrify (RemovedVertex v))
        (@Quiver.symmetrifyQuiver (RemovedVertex v)
          (removeQuiver e₀ ha hn)) _ _ _
        (removeSymmPath e₀ ha hn p)
        (removeSymmEdgePath e₀ ha hn e)
def removedMarkedGraph {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {v : V} (hbase : M.base ≠ v)
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex M.labeling v color) :
    @MarkedBinaryGraph G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn) n :=
  @MarkedBinaryGraph.mk G H (RemovedVertex v) _ _
    (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn) n
    ⟨M.base, hbase⟩
    (removeLabelling M.labeling e₀ ha hn color hmono)
    (fun i =>
      @Quiver.Path.cast (RemovedVertex v) (removeQuiver e₀ ha hn)
        _ _ _ _
        (removeEndpoint_eq_of_ne (removeAnchorTarget e₀ ha hn) hbase)
        (removeEndpoint_eq_of_ne (removeAnchorTarget e₀ ha hn) hbase)
        (removePath e₀ ha hn (M.loops i)))
end GeneralGrushko
end MarshallHall


