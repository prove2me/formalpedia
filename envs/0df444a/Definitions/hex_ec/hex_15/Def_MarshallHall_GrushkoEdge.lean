-- Prove2me | Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
-- name    : MarshallHall_GrushkoEdge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:18:24.337836+00:00
-- url     : https://prove2.me/theorems/ec1534f4-b648-5460-bb25-58ef83bf2533
-- title:
--   Grushko Edge
-- statement:
--   Definitions and structural lemmas for Grushko Edge, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean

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
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
def ReverseFree : Prop :=
  ∀ e : AllArrow (V := V), allArrowReverse e ≠ e
noncomputable def allArrowIndex (e : AllArrow (V := V)) :
    Fin (Fintype.card (AllArrow (V := V))) :=
  Fintype.equivFin (AllArrow (V := V)) e
def EdgeRepresentative :=
  {e : AllArrow (V := V) //
    (allArrowIndex e).val <
      (allArrowIndex (allArrowReverse e)).val}
noncomputable instance edgeRepresentativeFintype :
    Fintype (EdgeRepresentative (V := V)) := by
  classical
  apply Fintype.subtype (Finset.univ.filter (fun e : AllArrow (V := V) =>
    (allArrowIndex e).val <
      (allArrowIndex (allArrowReverse e)).val))
  intro e
  simp
theorem edgeRepresentative_lt_reverse
    (hfree : ReverseFree (V := V)) (e : EdgeRepresentative (V := V)) :
    (allArrowIndex e.1).val <
      (allArrowIndex (allArrowReverse e.1)).val :=
  e.2
noncomputable def reverse_mem_edgeRepresentative
    (hfree : ReverseFree (V := V)) (e : AllArrow (V := V))
    (hne : ¬ (allArrowIndex e).val <
      (allArrowIndex (allArrowReverse e)).val) :
    EdgeRepresentative (V := V) := by
  refine ⟨allArrowReverse e, ?_⟩
  have hne' : (allArrowIndex (allArrowReverse e)).val ≠
      (allArrowIndex e).val := by
    intro h
    apply hfree e
    apply (Fintype.equivFin (AllArrow (V := V))).injective
    simpa only [allArrowIndex] using Fin.ext h
  have hlt : (allArrowIndex (allArrowReverse e)).val <
      (allArrowIndex e).val := by
    omega
  simpa only [allArrowReverse_reverse] using hlt
def edgeRepresentativeOrientation
    (e : EdgeRepresentative (V := V)) : Bool → AllArrow (V := V)
  | false => e.1
  | true => allArrowReverse e.1
theorem edgeRepresentativeOrientation_injective
    (hfree : ReverseFree (V := V)) :
    Function.Injective
      (fun p : EdgeRepresentative (V := V) × Bool =>
        edgeRepresentativeOrientation p.1 p.2) := by
  intro p q hpq
  rcases p with ⟨p, bp⟩
  rcases q with ⟨q, bq⟩
  cases bp <;> cases bq
  · have h : p.1 = q.1 := hpq
    cases p
    cases q
    simp_all
  · exfalso
    have hlt₁ := edgeRepresentative_lt_reverse hfree p
    have hlt₂ := edgeRepresentative_lt_reverse hfree q
    change p.1 = allArrowReverse q.1 at hpq
    have hrev : allArrowReverse q.1 = p.1 := hpq.symm
    have hidx : (allArrowIndex q.1).val < (allArrowIndex p.1).val := by
      simpa only [hrev] using hlt₂
    have hrev' : allArrowReverse p.1 = q.1 := by
      simpa only [allArrowReverse_reverse] using
        (congrArg (allArrowReverse (V := V)) hrev).symm
    have hidx' : (allArrowIndex p.1).val < (allArrowIndex q.1).val := by
      simpa only [hrev'] using hlt₁
    omega
  · exfalso
    have hlt₁ := edgeRepresentative_lt_reverse hfree p
    have hlt₂ := edgeRepresentative_lt_reverse hfree q
    change allArrowReverse p.1 = q.1 at hpq
    have hrev : p.1 = allArrowReverse q.1 := by
      simpa only [allArrowReverse_reverse] using
        congrArg (allArrowReverse (V := V)) hpq
    have hidx : (allArrowIndex p.1).val < (allArrowIndex q.1).val := by
      simpa only [hpq] using hlt₁
    have hidx' : (allArrowIndex q.1).val < (allArrowIndex p.1).val := by
      simpa only [hrev] using hlt₂
    omega
  · have h : allArrowReverse p.1 = allArrowReverse q.1 := hpq
    have h' : p.1 = q.1 := allArrowReverse_injective h
    cases p
    cases q
    simp_all
noncomputable def edgeRepresentativeOrientationEquiv
    (hfree : ReverseFree (V := V)) :
    EdgeRepresentative (V := V) × Bool ≃ AllArrow (V := V) := by
  classical
  apply Equiv.ofBijective
    (fun p : EdgeRepresentative (V := V) × Bool =>
      edgeRepresentativeOrientation p.1 p.2)
  constructor
  · exact edgeRepresentativeOrientation_injective hfree
  · intro e
    by_cases hlt : (allArrowIndex e).val <
        (allArrowIndex (allArrowReverse e)).val
    · refine ⟨(⟨e, hlt⟩, false), ?_⟩
      rfl
    · let er : EdgeRepresentative (V := V) :=
        reverse_mem_edgeRepresentative hfree e hlt
      refine ⟨(er, true), ?_⟩
      change allArrowReverse (allArrowReverse e) = e
      simp
def edgeRepresentativeLabel
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e : EdgeRepresentative (V := V)) : Sum G H :=
  allArrowLabel L e.1
def padSeparated {m n : ℕ} (h : m ≤ n) (s : Fin m → Sum G H) :
    Fin n → Sum G H := fun i =>
  if hi : i.val < m then s ⟨i.val, hi⟩ else Sum.inl 1
end GeneralGrushko
end MarshallHall


