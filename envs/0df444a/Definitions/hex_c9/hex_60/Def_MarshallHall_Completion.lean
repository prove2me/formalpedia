-- Prove2me | Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
-- name    : MarshallHall_Completion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:09:41.212453+00:00
-- url     : https://prove2.me/theorems/c9605f0e-4dac-541e-b24b-288da87244d6
-- title:
--   Completion
-- statement:
--   Definitions and structural lemmas for Completion, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Completion.lean

import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
namespace MarshallHall
universe u
variable {α : Type u} [DecidableEq α]
def goodGeneratorEdge (H : Subgroup (FreeGroup α)) {O : Type u}
    [MulAction (FreeGroup α) O]
    [IsFreeGroupoid (ActionCategory (FreeGroup α) O)]
    (q : O → LeftCosetQuotient H)
    {a b : IsFreeGroupoid.Generators (ActionCategory (FreeGroup α) O)}
    (e : a ⟶ b) : Prop :=
  leftMulEquiv H (IsFreeGroupoid.of e).val (q a.back) = q b.back
def goodSymmetricEdge (H : Subgroup (FreeGroup α)) {O : Type u}
    [MulAction (FreeGroup α) O]
    [IsFreeGroupoid (ActionCategory (FreeGroup α) O)]
    (q : O → LeftCosetQuotient H)
    {a b : Symmetrify (IsFreeGroupoid.Generators
      (ActionCategory (FreeGroup α) O))} (e : a ⟶ b) : Prop :=
  Sum.recOn e
    (fun f => goodGeneratorEdge H q f)
    (fun f => goodGeneratorEdge H q f)
def goodSymmetricSubquiver (H : Subgroup (FreeGroup α)) {O : Type u}
    [MulAction (FreeGroup α) O]
    [IsFreeGroupoid (ActionCategory (FreeGroup α) O)]
    (q : O → LeftCosetQuotient H) :
    WideSubquiver (Symmetrify (IsFreeGroupoid.Generators
      (ActionCategory (FreeGroup α) O))) :=
  fun a b => {e | goodSymmetricEdge H q e}
def flatGeodesicSubtree {V : Type u} [Quiver V]
    (P : WideSubquiver V) (r : P)
    [RootedConnected r] : WideSubquiver V :=
  fun a b => {e | ∃ (he : e ∈ P a b) (p : @Path (WideSubquiver.toType V P)
      P.quiver r a),
      shortestPath r b = p.cons ⟨e, he⟩}
instance flatGeodesicArborescence {V : Type u} [Quiver V]
    (P : WideSubquiver V) (r : P)
    [RootedConnected r] : Arborescence (flatGeodesicSubtree P r) := by
  letI : Quiver (WideSubquiver.toType V P) := P.quiver
  let T := flatGeodesicSubtree P r
  change Arborescence (WideSubquiver.toType V T)
  apply @arborescenceMk (WideSubquiver.toType V T) T.quiver (r : T)
    (fun b => (shortestPath r b).length)
  · rintro a b ⟨e, ⟨he, p, h⟩⟩
    erw [h, Path.length_cons]
    rw [Nat.lt_succ_iff]
    apply shortest_path_spec
  · rintro a b c ⟨e, ⟨he, p, h⟩⟩ ⟨f, ⟨hf, q, j⟩⟩
    cases h.symm.trans j
    constructor <;> rfl
  · intro b
    rcases hp : shortestPath r b with (_ | ⟨p, e⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨_, ⟨e.1, ⟨e.2, p, hp⟩⟩⟩
def coreCondition {H : Subgroup (FreeGroup α)}
    (A : Set (LeftCosetQuotient H)) (u : List (α × Bool)) : Prop :=
  ∀ v ∈ List.tails u, ∀ x ∈ actionStates v,
    (Quotient.mk'' x : LeftCosetQuotient H) ∈ A
end MarshallHall


