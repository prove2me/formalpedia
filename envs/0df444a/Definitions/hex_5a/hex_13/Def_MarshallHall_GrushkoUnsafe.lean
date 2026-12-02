-- Prove2me | Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
-- name    : MarshallHall_GrushkoUnsafe
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:28:23.985295+00:00
-- url     : https://prove2.me/theorems/5a13fd59-1ed2-5e3e-bfa6-54c232a903e0
-- title:
--   Grushko Unsafe
-- statement:
--   Definitions and structural lemmas for Grushko Unsafe, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnsafe.lean

import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_26.hex_d1.Thm_MarshallHall_GeneralGrushko_removeSymmPath_cons
import Theorems.hex_48.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmPath_nil
import Theorems.hex_a7.hex_28.Thm_MarshallHall_GeneralGrushko_unfoldNew_ne_vertexAt_of_ne_source
import Theorems.hex_49.hex_bc.Thm_MarshallHall_GeneralGrushko_unfoldOld_ne_new
import Theorems.hex_99.hex_e3.Thm_MarshallHall_GeneralGrushko_unfoldVertexAt_of_ne
import Theorems.hex_d1.hex_41.Thm_MarshallHall_GeneralGrushko_unfold_old_incident_color
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.GeneralGrushko.removePath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removePath_nil
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_vertex
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removeSymmPath_nil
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
theorem foldVertexMk_eq_of_not_eq {a b x y : V}
    (hxy : foldVertexMk (a := a) (b := b) x =
      foldVertexMk (a := a) (b := b) y)
    (hya : y ≠ a) (hyb : y ≠ b) :
    x = y := by
  have hcode : foldCode a b x = foldCode a b y := by
    have h := congrArg (foldCodeQuotient a b) hxy
    change foldCode a b x = foldCode a b y at h
    exact h
  have hyne : foldCode a b y ≠ none := by
    intro hy
    rcases (foldCode_eq_none_iff (a := a) (b := b) (v := y)).mp hy with
      rfl | rfl
    · exact hya rfl
    · exact hyb rfl
  cases hx : foldCode a b x with
  | none =>
      exfalso
      apply hyne
      rw [← hcode, hx]
  | some e =>
      have hye : foldCode a b y = some e := by
        rw [← hcode, hx]
      have hxe := (foldCode_eq_some_iff (a := a) (b := b)
        (v := x) e).mp hx
      have hye' := (foldCode_eq_some_iff (a := a) (b := b)
        (v := y) e).mp hye
      exact hxe.symm.trans hye'
def HasRemovedMarkedGraph {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {v : V} (hbase : M.base ≠ v) (color : Bool)
    (hmono : MonochromaticVertex M.labeling v color)
    (hgen : M.IsGenerating) (hconn : M.WeaklyConnected)
    (hfree : ReverseFree (V := V))
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) : Prop :=
  ∃ e₀ : AllArrow (V := V),
    ∃ ha : allArrowSource e₀ = v,
      ∃ hn : allArrowTarget e₀ ≠ v,
        letI : Fintype (RemovedVertex v) := removedVertexFintype v
        letI : Quiver (RemovedVertex v) := removeQuiver e₀ ha hn
        letI : HasInvolutiveReverse (RemovedVertex v) :=
          removeHasReverse e₀ ha hn
        letI (x y : RemovedVertex v) :
            Fintype (@Quiver.Hom (RemovedVertex v)
              (removeQuiver e₀ ha hn) x y) :=
          removeQuiverHomFintype e₀ ha hn x y
        @MarkedBinaryGraph.IsGenerating n G H (RemovedVertex v) _ _
            (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
            (removedMarkedGraph M hbase e₀ ha hn color hmono) ∧
          @MarkedBinaryGraph.WeaklyConnected n G H (RemovedVertex v) _ _
            (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
            (removedMarkedGraph M hbase e₀ ha hn color hmono) ∧
          ReverseFree (V := RemovedVertex v) ∧
          Fintype.card (@AllArrow (RemovedVertex v)
            (removeQuiver e₀ ha hn)) ≤
            2 * (n + Fintype.card (RemovedVertex v) - 1) ∧
          Fintype.card (RemovedVertex v) < Fintype.card V
theorem foldedUnfoldOld_incident_color {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base)
    {b : Symmetrify V}
    (hb : (show V from b) ≠ allArrowSource e₀)
    (e₁ : @AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver M.labeling e₀)) :
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
      unfoldQuiver M.labeling e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse M.labeling e₀
    letI (x y : UnfoldVertex (allArrowSource e₀)) :
        Fintype (x ⟶ y) :=
      unfoldQuiverHomFintype M.labeling e₀ x y
    ∀ (e : @AllArrow
      (foldVertex (unfoldNew (allArrowSource e₀))
        (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
          (show V from b) (unfoldEdgeColor M.labeling e₀)))
      (foldQuiver e₁)),
      e.1 = foldVertexMk (unfoldOld (allArrowSource e₀)) ∨
        e.2.1 = foldVertexMk (unfoldOld (allArrowSource e₀)) →
      binarySumIndex (G := G) (H := H)
          (@allArrowLabel
            (foldVertex (unfoldNew (allArrowSource e₀))
              (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
                (show V from b) (unfoldEdgeColor M.labeling e₀)))
            G H _ _ (foldQuiver e₁) (foldHasReverse e₁)
            (foldLabelling
              (unfoldedMarkedGraphNew M e₀ ha).labeling e₁) e) =
        unfoldEdgeColor M.labeling e₀ := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
    unfoldQuiver M.labeling e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse M.labeling e₀
  letI (x y : UnfoldVertex (allArrowSource e₀)) :
      Fintype (x ⟶ y) :=
    unfoldQuiverHomFintype M.labeling e₀ x y
  intro e hinc
  let a : UnfoldVertex (allArrowSource e₀) :=
    unfoldNew (allArrowSource e₀)
  let b₁ : UnfoldVertex (allArrowSource e₀) :=
    unfoldVertexAt M.labeling (allArrowSource e₀) e₀
      (show V from b) (unfoldEdgeColor M.labeling e₀)
  have hab : a ≠ b₁ := by
    dsimp [a, b₁]
    exact unfoldNew_ne_vertexAt_of_ne_source M.labeling e₀ hb
  have holda : unfoldOld (allArrowSource e₀) ≠ a := by
    exact unfoldOld_ne_new (allArrowSource e₀)
  have holdb : unfoldOld (allArrowSource e₀) ≠ b₁ := by
    dsimp [b₁]
    rw [unfoldVertexAt_of_ne M.labeling (show V from b)
      (unfoldEdgeColor M.labeling e₀) hb]
    dsimp [UnfoldVertex, unfoldOld]
    intro h
    cases h
  rcases e with ⟨x, y, e⟩
  rcases e with ⟨edge, hs, ht⟩
  rcases hinc with hsrc_inc | htgt_inc
  · have hsrcfold :
        foldVertexMk (a := a) (b := b₁) (allArrowSource edge.1) =
          foldVertexMk (a := a) (b := b₁)
            (unfoldOld (allArrowSource e₀)) := by
      calc
        foldVertexMk (a := a) (b := b₁) (allArrowSource edge.1) =
            foldEdgeSource e₁ edge := rfl
        _ = x := hs
        _ = foldVertexMk (a := a) (b := b₁)
            (unfoldOld (allArrowSource e₀)) := hsrc_inc
    have hsrc : allArrowSource edge.1 =
        unfoldOld (allArrowSource e₀) := by
      exact foldVertexMk_eq_of_not_eq hsrcfold holda holdb
    have hincold : unfoldOldIncident M.labeling e₀ edge.1 :=
      Or.inl hsrc
    change binarySumIndex (G := G) (H := H)
        (unfoldEdgeLabel M.labeling e₀ edge.1.2.2.1) =
      unfoldEdgeColor M.labeling e₀
    exact unfold_old_incident_color M.labeling e₀ edge.1 hincold
  · have htgtfold :
        foldVertexMk (a := a) (b := b₁) (allArrowTarget edge.1) =
          foldVertexMk (a := a) (b := b₁)
            (unfoldOld (allArrowSource e₀)) := by
      calc
        foldVertexMk (a := a) (b := b₁) (allArrowTarget edge.1) =
            foldEdgeTarget e₁ edge := rfl
        _ = y := ht
        _ = foldVertexMk (a := a) (b := b₁)
            (unfoldOld (allArrowSource e₀)) := htgt_inc
    have htgt : allArrowTarget edge.1 =
        unfoldOld (allArrowSource e₀) := by
      exact foldVertexMk_eq_of_not_eq htgtfold holda holdb
    have hincold : unfoldOldIncident M.labeling e₀ edge.1 :=
      Or.inr htgt
    change binarySumIndex (G := G) (H := H)
        (unfoldEdgeLabel M.labeling e₀ edge.1.2.2.1) =
      unfoldEdgeColor M.labeling e₀
    exact unfold_old_incident_color M.labeling e₀ edge.1 hincold
end GeneralGrushko
end MarshallHall


