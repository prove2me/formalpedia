-- Prove2me | Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
-- name    : MarshallHall_GrushkoInvariant
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:20:00.436162+00:00
-- url     : https://prove2.me/theorems/6cb00232-e411-5c24-a26c-2dd836a5af4c
-- title:
--   Grushko Invariant
-- statement:
--   Definitions and structural lemmas for Grushko Invariant, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean

import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
namespace MarshallHall
namespace GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
def roseAllArrowEquiv {n : ℕ} (w : Fin n → List (Sum G H)) :
    AllArrow (V := RoseVertex w) ≃ RoseEdge w :=
  { toFun := fun e => e.2.2.1
    invFun := fun e =>
      ⟨roseEdgeSource e, roseEdgeTarget e, ⟨e, rfl, rfl⟩⟩
    left_inv := by
      intro e
      cases e with
      | mk a be =>
          cases be with
          | mk b e =>
              cases e with
              | mk edge h =>
                  cases h.1
                  cases h.2
                  rfl
    right_inv := by
      intro e
      rfl }
def roseEdgeSigmaEquiv {n : ℕ} (w : Fin n → List (Sum G H)) :
    RoseEdge w ≃ Σ i : Fin n, Fin ((w i).length) × Bool :=
  { toFun := fun e => ⟨e.i, e.k, e.forward⟩
    invFun := fun e => ⟨e.1, e.2.1, e.2.2⟩
    left_inv := by
      intro e
      cases e
      rfl
    right_inv := by
      intro e
      rfl }
noncomputable instance roseEdgeFintype {n : ℕ}
    (w : Fin n → List (Sum G H)) : Fintype (RoseEdge w) :=
  Fintype.ofEquiv (Σ i : Fin n, Fin ((w i).length) × Bool)
    (roseEdgeSigmaEquiv w).symm
noncomputable instance roseHomFintype {n : ℕ}
    (w : Fin n → List (Sum G H)) (a b : RoseVertex w) :
    Fintype (@Quiver.Hom (RoseVertex w) (roseQuiver w) a b) := by
  classical
  change Fintype {e : RoseEdge w // roseEdgeSource e = a ∧ roseEdgeTarget e = b}
  infer_instance
noncomputable instance roseAllArrowFintype {n : ℕ}
    (w : Fin n → List (Sum G H)) :
    Fintype (AllArrow (V := RoseVertex w)) := by
  letI (a b : RoseVertex w) : Fintype (@Quiver.Hom
      (RoseVertex w) (roseQuiver w) a b) := roseHomFintype w a b
  exact allArrowFintype
end GeneralGrushko
end MarshallHall


