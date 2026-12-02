-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfold_allArrow_reverse_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:24:26.078311+00:00
-- url     : https://prove2.me/submissions/45de6ea5-58b5-42c8-a5c1-3a6ddd5f334e

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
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
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    (hfree : ReverseFree (V := V)) :
    letI : Fintype (UnfoldVertex (allArrowSource e₀)) :=
      unfoldVertexFintype (allArrowSource e₀)
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
      unfoldQuiver L e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse L e₀
    letI (x y : UnfoldVertex (allArrowSource e₀)) : Fintype (x ⟶ y) :=
      unfoldQuiverHomFintype L e₀ x y
    ∀ e : @AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀), allArrowReverse e ≠ e := by
  letI : Fintype (UnfoldVertex (allArrowSource e₀)) :=
    unfoldVertexFintype (allArrowSource e₀)
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  letI (x y : UnfoldVertex (allArrowSource e₀)) : Fintype (x ⟶ y) :=
    unfoldQuiverHomFintype L e₀ x y
  intro e he
  rcases e with ⟨x, y, e⟩
  rcases e with ⟨edge, hs, ht⟩
  have hedge : unfoldEdgeReverse edge = edge := by
    have he' := congrArg
      (fun z : @AllArrow (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀) => z.2.2.1) he
    change unfoldEdgeReverse edge = edge at he'
    exact he'
  cases edge with
  | inl e =>
      apply hfree e
      simpa [unfoldEdgeReverse] using hedge
  | inr b => cases b <;> simp [unfoldEdgeReverse] at hedge
end MarshallHall.GeneralGrushko
