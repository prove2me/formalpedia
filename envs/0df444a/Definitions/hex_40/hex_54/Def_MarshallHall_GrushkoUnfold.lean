-- Prove2me | Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
-- name    : MarshallHall_GrushkoUnfold
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:23:04.271423+00:00
-- url     : https://prove2.me/theorems/4054921d-ffa4-5ac2-a5c3-50f7ce460581
-- title:
--   Grushko Unfold
-- statement:
--   Definitions and structural lemmas for Grushko Unfold, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Theorems.hex_1d.hex_7d.Thm_MarshallHall_GeneralGrushko_allArrowLabel_reverse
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
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
def UnfoldVertex (a : V) := {x : V // x ≠ a} ⊕ Bool
noncomputable instance unfoldVertexFintype (a : V) : Fintype (UnfoldVertex a) := by
  classical
  dsimp [UnfoldVertex]
  infer_instance
def unfoldOld (a : V) : UnfoldVertex a := Sum.inr false
def unfoldNew (a : V) : UnfoldVertex a := Sum.inr true
def unfoldEdgeColor (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e : AllArrow (V := V)) : Bool :=
  binarySumIndex (G := G) (H := H) (allArrowLabel L e)
def unfoldVertexAt (L : BinaryLabelling (G := G) (H := H) (V := V))
    (a : V) (e₀ : AllArrow (V := V)) (x : V) (c : Bool) :
    UnfoldVertex a :=
  by
    classical
    exact if h : x = a then
      Sum.inr (if c = unfoldEdgeColor L e₀ then false else true)
    else
      Sum.inl ⟨x, h⟩
theorem unfoldVertexAt_eq_old_iff
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (a : V) (e₀ : AllArrow (V := V)) (x : V) (c : Bool) :
    unfoldVertexAt L a e₀ x c = unfoldOld a ↔
      x = a ∧ c = unfoldEdgeColor L e₀ := by
  classical
  by_cases hx : x = a
  · subst x
    cases hcol : unfoldEdgeColor L e₀ <;> cases c <;>
      dsimp [UnfoldVertex, unfoldVertexAt, unfoldOld] <;>
        simp [hcol]
  · dsimp [UnfoldVertex, unfoldVertexAt, unfoldOld]
    simp [hx]
theorem unfoldVertexAt_eq_new_iff
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (a : V) (e₀ : AllArrow (V := V)) (x : V) (c : Bool) :
    unfoldVertexAt L a e₀ x c = unfoldNew a ↔
      x = a ∧ c ≠ unfoldEdgeColor L e₀ := by
  classical
  by_cases hx : x = a
  · subst x
    cases hcol : unfoldEdgeColor L e₀ <;> cases c <;>
      dsimp [UnfoldVertex, unfoldVertexAt, unfoldNew] <;>
        simp [hcol]
  · dsimp [UnfoldVertex, unfoldVertexAt, unfoldNew]
    simp [hx]
theorem unfoldEdgeColor_reverse
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e : AllArrow (V := V)) :
    unfoldEdgeColor L (allArrowReverse e) = unfoldEdgeColor L e := by
  simp only [unfoldEdgeColor, allArrowLabel_reverse,
    binarySumIndex_factorWordInv]
abbrev UnfoldEdge (e₀ : AllArrow (V := V)) :=
  AllArrow (V := V) ⊕ Bool
noncomputable instance unfoldEdgeFintype (e₀ : AllArrow (V := V)) :
    Fintype (UnfoldEdge (V := V) e₀) := by
  dsimp [UnfoldEdge]
  infer_instance
def unfoldEdgeReverse {e₀ : AllArrow (V := V)} :
    UnfoldEdge (V := V) e₀ → UnfoldEdge (V := V) e₀
  | Sum.inl e => Sum.inl (allArrowReverse e)
  | Sum.inr false => Sum.inr true
  | Sum.inr true => Sum.inr false
@[simp] theorem unfoldEdgeReverse_reverse {e₀ : AllArrow (V := V)}
    (e : UnfoldEdge (V := V) e₀) :
    unfoldEdgeReverse (unfoldEdgeReverse e) = e := by
  cases e with
  | inl e => simp [unfoldEdgeReverse]
  | inr b => cases b <;> rfl
def unfoldEdgeSource
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    UnfoldEdge (V := V) e₀ → UnfoldVertex (allArrowSource e₀)
  | Sum.inl e =>
      unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowSource e) (unfoldEdgeColor L e)
  | Sum.inr false => unfoldNew (allArrowSource e₀)
  | Sum.inr true =>
      unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowTarget e₀) (unfoldEdgeColor L e₀)
def unfoldEdgeTarget
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    UnfoldEdge (V := V) e₀ → UnfoldVertex (allArrowSource e₀)
  | Sum.inl e =>
      unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowTarget e) (unfoldEdgeColor L e)
  | Sum.inr false =>
      unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowTarget e₀) (unfoldEdgeColor L e₀)
  | Sum.inr true => unfoldNew (allArrowSource e₀)
theorem unfoldEdgeSource_reverse
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (e : UnfoldEdge (V := V) e₀) :
    unfoldEdgeSource L e₀ (unfoldEdgeReverse e) =
      unfoldEdgeTarget L e₀ e := by
  cases e with
  | inl e =>
      simp [unfoldEdgeSource, unfoldEdgeTarget, unfoldEdgeReverse,
        unfoldEdgeColor_reverse]
  | inr b => cases b <;> rfl
theorem unfoldEdgeTarget_reverse
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (e : UnfoldEdge (V := V) e₀) :
    unfoldEdgeTarget L e₀ (unfoldEdgeReverse e) =
      unfoldEdgeSource L e₀ e := by
  cases e with
  | inl e =>
      simp [unfoldEdgeSource, unfoldEdgeTarget, unfoldEdgeReverse,
        unfoldEdgeColor_reverse]
  | inr b => cases b <;> rfl
@[reducible] def unfoldQuiver
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    Quiver (UnfoldVertex (allArrowSource e₀)) where
  Hom x y := {e : UnfoldEdge (V := V) e₀ //
    unfoldEdgeSource L e₀ e = x ∧ unfoldEdgeTarget L e₀ e = y}
noncomputable def unfoldQuiverHomFintype
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (x y : UnfoldVertex (allArrowSource e₀)) :
    Fintype (@Quiver.Hom (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) x y) := by
  classical
  change Fintype {e : UnfoldEdge (V := V) e₀ //
    unfoldEdgeSource L e₀ e = x ∧ unfoldEdgeTarget L e₀ e = y}
  infer_instance
noncomputable instance unfoldAllArrowFintype
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    Fintype (@AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)) := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI (x y : UnfoldVertex (allArrowSource e₀)) :
      Fintype (x ⟶ y) := by
    exact unfoldQuiverHomFintype L e₀ x y
  exact allArrowFintype
def unfoldReverseArrow
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {x y : UnfoldVertex (allArrowSource e₀)}
    (e : @Quiver.Hom (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) x y) :
    @Quiver.Hom (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) y x := by
  refine ⟨unfoldEdgeReverse e.1, ?_, ?_⟩
  · rw [unfoldEdgeSource_reverse, e.2.2]
  · rw [unfoldEdgeTarget_reverse, e.2.1]
def unfoldHasReverse
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    @Quiver.HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) :=
  @Quiver.HasInvolutiveReverse.mk
    (UnfoldVertex (allArrowSource e₀))
    (unfoldQuiver L e₀)
    (@Quiver.HasReverse.mk
      (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (fun {x y} e => unfoldReverseArrow L e₀ e))
    (by
      intro x y e
      apply Subtype.ext
      exact unfoldEdgeReverse_reverse e.1)
def unfoldEdgeLabel
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) : UnfoldEdge (V := V) e₀ → Sum G H
  | Sum.inl e => allArrowLabel L e
  | Sum.inr false => allArrowLabel L e₀
  | Sum.inr true => factorWordInv (allArrowLabel L e₀)
theorem unfoldEdgeLabel_reverse
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (e : UnfoldEdge (V := V) e₀) :
    unfoldEdgeLabel L e₀ (unfoldEdgeReverse e) =
      factorWordInv (unfoldEdgeLabel L e₀ e) := by
  cases e with
  | inl e =>
      simp [unfoldEdgeLabel, unfoldEdgeReverse, allArrowLabel_reverse]
  | inr b =>
      cases b
      · rfl
      · simp [unfoldEdgeLabel, unfoldEdgeReverse,
          factorWordInv_factorWordInv]
def unfoldLabelling
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    @BinaryLabelling G H (UnfoldVertex (allArrowSource e₀)) _ _
      (unfoldQuiver L e₀) (unfoldHasReverse L e₀) := by
  exact @BinaryLabelling.mk G H (UnfoldVertex (allArrowSource e₀)) _ _
    (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
    (fun {x y} e => unfoldEdgeLabel L e₀ e.1)
    (by
      intro x y e
      exact unfoldEdgeLabel_reverse L e₀ e.1)
def unfoldOldIncident
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    (e : @AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)) : Prop :=
  e.1 = unfoldOld (allArrowSource e₀) ∨
    e.2.1 = unfoldOld (allArrowSource e₀)
def unfoldOriginalEdge
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y) :
    @Quiver.Hom (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldVertexAt L (allArrowSource e₀) e₀ x
        (unfoldEdgeColor L (allArrowOf e)))
      (unfoldVertexAt L (allArrowSource e₀) e₀ y
        (unfoldEdgeColor L (allArrowOf e))) :=
  ⟨Sum.inl (allArrowOf e), rfl, rfl⟩
def unfoldOriginalEdgeAtColor
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y)
    (color : Bool) (hc : unfoldEdgeColor L (allArrowOf e) = color) :
    @Quiver.Hom (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldVertexAt L (allArrowSource e₀) e₀ x color)
      (unfoldVertexAt L (allArrowSource e₀) e₀ y color) := by
  refine ⟨Sum.inl (allArrowOf e), ?_, ?_⟩
  · change unfoldVertexAt L (allArrowSource e₀) e₀ x
      (unfoldEdgeColor L (allArrowOf e)) =
        unfoldVertexAt L (allArrowSource e₀) e₀ x color
    rw [hc]
  · change unfoldVertexAt L (allArrowSource e₀) e₀ y
      (unfoldEdgeColor L (allArrowOf e)) =
        unfoldVertexAt L (allArrowSource e₀) e₀ y color
    rw [hc]
def unfoldMonochromaticPath
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool) :
    ∀ {x y : V} (p : @Quiver.Path V _ x y),
      L.IsMonochromatic p color →
      @Quiver.Path (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)
        (unfoldVertexAt L (allArrowSource e₀) e₀ x color)
        (unfoldVertexAt L (allArrowSource e₀) e₀ y color)
  | _, _, Path.nil, _ =>
      @Quiver.Path.nil (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) _
  | _, _, Path.cons p e, hp => by
      have htail : L.IsMonochromatic p color := by
        intro z hz
        exact hp z (by
          simp only [BinaryLabelling.pathLabels, List.mem_append]
          exact Or.inl hz)
      have hecolor : binarySumIndex (G := G) (H := H) (L.label e) = color := by
        exact hp (L.label e) (by
          simp only [BinaryLabelling.pathLabels, List.mem_append,
            List.mem_singleton]
          exact Or.inr trivial)
      have hecolor' : unfoldEdgeColor L (allArrowOf e) = color := by
        exact hecolor
      have edge := unfoldOriginalEdgeAtColor L e₀ e color hecolor'
      exact @Quiver.Path.cons
        (UnfoldVertex (allArrowSource e₀)) (unfoldQuiver L e₀)
        (unfoldVertexAt L (allArrowSource e₀) e₀ _ color) _
        (unfoldVertexAt L (allArrowSource e₀) e₀ _ color)
        (unfoldMonochromaticPath L e₀ color p htail) edge
def unfoldAllArrowEquivEdge
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    @AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) ≃ UnfoldEdge (V := V) e₀ :=
  { toFun := fun e => e.2.2.1
    invFun := fun e =>
      ⟨unfoldEdgeSource L e₀ e, unfoldEdgeTarget L e₀ e,
        ⟨e, rfl, rfl⟩⟩
    left_inv := by
      intro e
      cases e with
      | mk x be =>
          cases be with
          | mk y e =>
              cases e with
              | mk edge h =>
                  cases h.1
                  cases h.2
                  rfl
    right_inv := by
      intro e
      rfl }
def unfoldBaseEdge
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    @Quiver.Hom (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldOld (allArrowSource e₀))
      (unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowTarget e₀) (unfoldEdgeColor L e₀)) := by
  refine ⟨Sum.inl e₀, ?_, rfl⟩
  change unfoldVertexAt L (allArrowSource e₀) e₀
      (allArrowSource e₀) (unfoldEdgeColor L e₀) =
    unfoldOld (allArrowSource e₀)
  exact (unfoldVertexAt_eq_old_iff L (allArrowSource e₀) e₀
    (allArrowSource e₀) (unfoldEdgeColor L e₀)).mpr ⟨rfl, rfl⟩
def unfoldBaseReverseEdge
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    @Quiver.Hom (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowTarget e₀) (unfoldEdgeColor L e₀))
      (unfoldOld (allArrowSource e₀)) := by
  refine ⟨Sum.inl (allArrowReverse e₀), ?_, ?_⟩
  · change unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowTarget e₀) (unfoldEdgeColor L (allArrowReverse e₀)) =
      unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowTarget e₀) (unfoldEdgeColor L e₀)
    rw [unfoldEdgeColor_reverse]
  · change unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowSource e₀) (unfoldEdgeColor L (allArrowReverse e₀)) =
      unfoldOld (allArrowSource e₀)
    rw [unfoldEdgeColor_reverse]
    exact (unfoldVertexAt_eq_old_iff L (allArrowSource e₀) e₀
      (allArrowSource e₀) (unfoldEdgeColor L e₀)).mpr ⟨rfl, rfl⟩
def unfoldDuplicateForward
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    @Quiver.Hom (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowTarget e₀) (unfoldEdgeColor L e₀)) :=
  ⟨Sum.inr false, rfl, rfl⟩
def unfoldDuplicateBackward
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    @Quiver.Hom (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowTarget e₀) (unfoldEdgeColor L e₀))
      (unfoldNew (allArrowSource e₀)) :=
  ⟨Sum.inr true, rfl, rfl⟩
def unfoldSwitchOldNew
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldOld (allArrowSource e₀))
      (unfoldNew (allArrowSource e₀)) :=
  by
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
    exact (unfoldBaseEdge L e₀).toPath.comp
      (unfoldDuplicateBackward L e₀).toPath
def unfoldSwitchNewOld
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldNew (allArrowSource e₀))
      (unfoldOld (allArrowSource e₀)) :=
  by
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
    exact (unfoldDuplicateForward L e₀).toPath.comp
      (unfoldBaseReverseEdge L e₀).toPath
def unfoldCanonical (a x : V) : UnfoldVertex a := by
  classical
  exact if h : x = a then unfoldOld a else Sum.inl ⟨x, h⟩
theorem unfoldCanonical_eq_old (a : V) :
    unfoldCanonical a a = unfoldOld a := by
  simp [unfoldCanonical]
theorem unfoldCanonical_eq_vertexAt_of_ne
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x : V} (hx : x ≠ allArrowSource e₀)
    (color : Bool) :
    unfoldCanonical (allArrowSource e₀) x =
      unfoldVertexAt L (allArrowSource e₀) e₀ x color := by
  unfold unfoldCanonical unfoldVertexAt
  erw [dif_neg hx, dif_neg hx]
theorem unfoldVertexAt_eq_new_of_ne_color
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool)
    (hc : color ≠ unfoldEdgeColor L e₀) :
    unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowSource e₀) color = unfoldNew (allArrowSource e₀) := by
  exact (unfoldVertexAt_eq_new_iff L (allArrowSource e₀) e₀
    (allArrowSource e₀) color).mpr ⟨rfl, hc⟩
def unfoldPrePath
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y) :
    @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldCanonical (allArrowSource e₀) x)
      (unfoldVertexAt L (allArrowSource e₀) e₀ x
        (unfoldEdgeColor L (allArrowOf e))) := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  by_cases hx : x ≠ allArrowSource e₀
  · exact @Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldVertexAt L (allArrowSource e₀) e₀ x
        (unfoldEdgeColor L (allArrowOf e)))
      (unfoldVertexAt L (allArrowSource e₀) e₀ x
        (unfoldEdgeColor L (allArrowOf e)))
      (unfoldCanonical (allArrowSource e₀) x)
      (unfoldVertexAt L (allArrowSource e₀) e₀ x
        (unfoldEdgeColor L (allArrowOf e)))
      (unfoldCanonical_eq_vertexAt_of_ne L e₀ hx
        (unfoldEdgeColor L (allArrowOf e))).symm rfl
      (@Quiver.Path.nil (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)
        (unfoldVertexAt L (allArrowSource e₀) e₀ x
          (unfoldEdgeColor L (allArrowOf e))))
  · have hx' : x = allArrowSource e₀ := by
      exact Classical.byContradiction hx
    subst x
    by_cases hcolor : unfoldEdgeColor L (allArrowOf e) =
        unfoldEdgeColor L e₀
    · exact @Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)
        (unfoldOld (allArrowSource e₀))
        (unfoldOld (allArrowSource e₀))
        (unfoldCanonical (allArrowSource e₀) (allArrowSource e₀))
        (unfoldVertexAt L (allArrowSource e₀) e₀
          (allArrowSource e₀) (unfoldEdgeColor L (allArrowOf e)))
        (unfoldCanonical_eq_old (allArrowSource e₀)).symm
        ((unfoldVertexAt_eq_old_iff L (allArrowSource e₀) e₀
          (allArrowSource e₀) (unfoldEdgeColor L (allArrowOf e))).mpr
          ⟨rfl, hcolor⟩).symm
        (@Quiver.Path.nil (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver L e₀) (unfoldOld (allArrowSource e₀)))
    · exact @Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)
        (unfoldOld (allArrowSource e₀))
        (unfoldNew (allArrowSource e₀))
        (unfoldCanonical (allArrowSource e₀) (allArrowSource e₀))
        (unfoldVertexAt L (allArrowSource e₀) e₀
          (allArrowSource e₀) (unfoldEdgeColor L (allArrowOf e)))
        (unfoldCanonical_eq_old (allArrowSource e₀)).symm
        (unfoldVertexAt_eq_new_of_ne_color L e₀
          (unfoldEdgeColor L (allArrowOf e)) hcolor).symm
        (unfoldSwitchOldNew L e₀)
def unfoldPostPath
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y) :
    @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldVertexAt L (allArrowSource e₀) e₀ y
        (unfoldEdgeColor L (allArrowOf e)))
      (unfoldCanonical (allArrowSource e₀) y) := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  by_cases hy : y ≠ allArrowSource e₀
  · exact @Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldVertexAt L (allArrowSource e₀) e₀ y
        (unfoldEdgeColor L (allArrowOf e)))
      (unfoldVertexAt L (allArrowSource e₀) e₀ y
        (unfoldEdgeColor L (allArrowOf e)))
      (unfoldVertexAt L (allArrowSource e₀) e₀ y
        (unfoldEdgeColor L (allArrowOf e)))
      (unfoldCanonical (allArrowSource e₀) y)
      rfl
      (unfoldCanonical_eq_vertexAt_of_ne L e₀ hy
        (unfoldEdgeColor L (allArrowOf e))).symm
      (@Quiver.Path.nil (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)
        (unfoldVertexAt L (allArrowSource e₀) e₀ y
          (unfoldEdgeColor L (allArrowOf e))))
  · have hy' : y = allArrowSource e₀ := by
      exact Classical.byContradiction hy
    subst y
    by_cases hcolor : unfoldEdgeColor L (allArrowOf e) =
        unfoldEdgeColor L e₀
    · exact @Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)
        (unfoldOld (allArrowSource e₀))
        (unfoldOld (allArrowSource e₀))
        (unfoldVertexAt L (allArrowSource e₀) e₀
          (allArrowSource e₀) (unfoldEdgeColor L (allArrowOf e)))
        (unfoldCanonical (allArrowSource e₀) (allArrowSource e₀))
        ((unfoldVertexAt_eq_old_iff L (allArrowSource e₀) e₀
          (allArrowSource e₀) (unfoldEdgeColor L (allArrowOf e))).mpr
          ⟨rfl, hcolor⟩).symm
        (unfoldCanonical_eq_old (allArrowSource e₀)).symm
        (@Quiver.Path.nil (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver L e₀) (unfoldOld (allArrowSource e₀)))
    · exact @Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)
        (unfoldNew (allArrowSource e₀))
        (unfoldOld (allArrowSource e₀))
        (unfoldVertexAt L (allArrowSource e₀) e₀
          (allArrowSource e₀) (unfoldEdgeColor L (allArrowOf e)))
        (unfoldCanonical (allArrowSource e₀) (allArrowSource e₀))
        (unfoldVertexAt_eq_new_of_ne_color L e₀
          (unfoldEdgeColor L (allArrowOf e)) hcolor).symm
        (unfoldCanonical_eq_old (allArrowSource e₀)).symm
        (unfoldSwitchNewOld L e₀)
def unfoldLiftEdge
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y) :
    @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldCanonical (allArrowSource e₀) x)
      (unfoldCanonical (allArrowSource e₀) y) := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  exact (unfoldPrePath L e₀ e).comp
    ((unfoldOriginalEdgeAtColor L e₀ e
      (unfoldEdgeColor L (allArrowOf e)) rfl).toPath.comp
      (unfoldPostPath L e₀ e))
def unfoldLiftPath
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    ∀ {x y : V}, @Quiver.Path V _ x y →
      @Quiver.Path (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)
        (unfoldCanonical (allArrowSource e₀) x)
        (unfoldCanonical (allArrowSource e₀) y)
  | _, _, Quiver.Path.nil =>
      @Quiver.Path.nil (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) _
  | _, _, Quiver.Path.cons p e =>
      @Quiver.Path.comp (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) _ _ _
        (unfoldLiftPath L e₀ p)
        (unfoldLiftEdge L e₀ e)
def unfoldSymmLiftArrow
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) x y) :
    @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldCanonical (allArrowSource e₀) (show V from x))
      (unfoldCanonical (allArrowSource e₀) (show V from y)) := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  cases e with
  | inl f =>
      exact unfoldLiftEdge L e₀ f
  | inr f =>
      exact @Quiver.Path.reverse (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) (unfoldHasReverse L e₀).toHasReverse _ _
        (unfoldLiftEdge L e₀ f)
def unfoldSymmLiftPath
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    ∀ {x y : Symmetrify V},
      @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) x y →
      @Quiver.Path (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)
        (unfoldCanonical (allArrowSource e₀) (show V from x))
        (unfoldCanonical (allArrowSource e₀) (show V from y))
  | _, _, Quiver.Path.nil =>
      @Quiver.Path.nil (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) _
  | _, _, Quiver.Path.cons p e =>
      @Quiver.Path.comp (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) _ _ _
        (unfoldSymmLiftPath L e₀ p)
        (unfoldSymmLiftArrow L e₀ e)
def unfoldSymmMonochromaticPath
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool) :
    ∀ {x y : Symmetrify V},
      (p : @Quiver.Path (Symmetrify V)
        (@Quiver.symmetrifyQuiver V _) x y) →
      L.symmIsMonochromatic p color →
      @Quiver.Path (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)
        (unfoldVertexAt L (allArrowSource e₀) e₀ (show V from x) color)
        (unfoldVertexAt L (allArrowSource e₀) e₀ (show V from y) color)
  | _, _, Quiver.Path.nil, _ =>
      @Quiver.Path.nil (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) _
  | _, _, Quiver.Path.cons p e, hp => by
      have htail : L.symmIsMonochromatic p color := by
        intro z hz
        exact hp z (by
          simp only [BinaryLabelling.symmPathLabels, List.mem_append]
          exact Or.inl hz)
      have hecolor' :
          binarySumIndex (G := G) (H := H) (L.symmLabel e) = color := by
        exact hp (L.symmLabel e) (by
          simp only [BinaryLabelling.symmPathLabels, List.mem_append,
            List.mem_singleton]
          exact Or.inr trivial)
      cases e with
      | inl f =>
          have hecolor :
              binarySumIndex (G := G) (H := H) (L.label f) = color := by
            simpa [BinaryLabelling.symmLabel] using hecolor'
          have hfmono : L.IsMonochromatic f.toPath color := by
            intro z hz
            have hz' : z = L.label f := by
              erw [L.pathLabels_toPath] at hz
              exact List.mem_singleton.mp hz
            rw [hz']
            exact hecolor
          exact @Quiver.Path.comp (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver L e₀) _ _ _
            (unfoldSymmMonochromaticPath L e₀ color p htail)
            (unfoldMonochromaticPath L e₀ color f.toPath hfmono)
      | inr f =>
          have hecolor :
              binarySumIndex (G := G) (H := H) (L.label f) = color := by
            change binarySumIndex (G := G) (H := H)
              (factorWordInv (L.label f)) = color at hecolor'
            simpa only [binarySumIndex_factorWordInv] using hecolor'
          have hfmono : L.IsMonochromatic f.toPath color := by
            intro z hz
            have hz' : z = L.label f := by
              erw [L.pathLabels_toPath] at hz
              exact List.mem_singleton.mp hz
            rw [hz']
            exact hecolor
          exact @Quiver.Path.comp (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver L e₀) _ _ _
            (unfoldSymmMonochromaticPath L e₀ color p htail)
            (@Quiver.Path.reverse (UnfoldVertex (allArrowSource e₀))
              (unfoldQuiver L e₀) (unfoldHasReverse L e₀).toHasReverse _ _
              (unfoldMonochromaticPath L e₀ color f.toPath hfmono))
def unfoldDuplicatePath
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {b : Symmetrify V}
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) (show V from allArrowTarget e₀) b)
    (hq : L.symmIsMonochromatic q (unfoldEdgeColor L e₀)) :
    @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)
      (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt L (allArrowSource e₀) e₀ (show V from b)
        (unfoldEdgeColor L e₀)) := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  exact (unfoldDuplicateForward L e₀).toPath.comp
    (unfoldSymmMonochromaticPath L e₀ (unfoldEdgeColor L e₀) q hq)
def unfoldPathEdges
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    ∀ {x y : UnfoldVertex (allArrowSource e₀)},
      @Quiver.Path (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) x y → List (UnfoldEdge (V := V) e₀)
  := by
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
    intro x y p
    induction p with
    | nil => exact []
    | cons p e ih => exact ih ++ [e.1]
def unfoldDuplicateFoldPath
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {b : Symmetrify V}
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) (show V from allArrowTarget e₀) b)
    (hq : L.symmIsMonochromatic q (unfoldEdgeColor L e₀)) :
    @Quiver.Path (Symmetrify (UnfoldVertex (allArrowSource e₀)))
      (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀))
      (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt L (allArrowSource e₀) e₀ (show V from b)
        (unfoldEdgeColor L e₀)) := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  let eD : @Quiver.Hom (Symmetrify (UnfoldVertex (allArrowSource e₀)))
      (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀))
      (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt L (allArrowSource e₀) e₀ (allArrowTarget e₀)
        (unfoldEdgeColor L e₀)) :=
    Sum.inl (unfoldDuplicateForward L e₀)
  exact eD.toPath.comp
    ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)).mapPath
      (unfoldSymmMonochromaticPath L e₀ (unfoldEdgeColor L e₀) q hq))
def unfoldedMarkedGraph {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base) :
    @MarkedBinaryGraph G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀) n := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
    unfoldQuiver M.labeling e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse M.labeling e₀
  have hbase :
      unfoldCanonical (allArrowSource e₀) M.base =
        unfoldOld (allArrowSource e₀) := by
    calc
      unfoldCanonical (allArrowSource e₀) M.base =
          unfoldCanonical (allArrowSource e₀) (allArrowSource e₀) :=
        congrArg (unfoldCanonical (allArrowSource e₀)) ha.symm
      _ = unfoldOld (allArrowSource e₀) :=
        unfoldCanonical_eq_old (allArrowSource e₀)
  refine
    { base := unfoldOld (allArrowSource e₀)
      labeling := unfoldLabelling M.labeling e₀
      loops := fun i => ?_ }
  exact @Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
    (unfoldQuiver M.labeling e₀)
    (unfoldCanonical (allArrowSource e₀) M.base)
    (unfoldCanonical (allArrowSource e₀) M.base)
    (unfoldOld (allArrowSource e₀))
    (unfoldOld (allArrowSource e₀)) hbase hbase
    (unfoldLiftPath M.labeling e₀ (M.loops i))
def unfoldedMarkedGraphNew {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base) :
    @MarkedBinaryGraph G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀) n := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
    unfoldQuiver M.labeling e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse M.labeling e₀
  have hbase :
      (unfoldedMarkedGraph M e₀ ha).base = unfoldOld (allArrowSource e₀) := rfl
  refine
    { base := unfoldNew (allArrowSource e₀)
      labeling := unfoldLabelling M.labeling e₀
      loops := fun i => by
        let oldLoop : @Quiver.Path (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver M.labeling e₀)
            (unfoldOld (allArrowSource e₀))
            (unfoldOld (allArrowSource e₀)) :=
          @Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver M.labeling e₀)
            (unfoldedMarkedGraph M e₀ ha).base
            (unfoldedMarkedGraph M e₀ ha).base
            (unfoldOld (allArrowSource e₀))
            (unfoldOld (allArrowSource e₀)) hbase hbase
            ((unfoldedMarkedGraph M e₀ ha).loops i)
        exact (unfoldSwitchNewOld M.labeling e₀).comp
          (oldLoop.comp (unfoldSwitchOldNew M.labeling e₀)) }
end GeneralGrushko
end MarshallHall


