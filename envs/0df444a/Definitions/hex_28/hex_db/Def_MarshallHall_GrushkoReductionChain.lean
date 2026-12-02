-- Prove2me | Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
-- name    : MarshallHall_GrushkoReductionChain
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:23:45.048945+00:00
-- url     : https://prove2.me/theorems/28db995f-cb3c-5d76-adb9-6cf6dbe76dd1
-- title:
--   Grushko Reduction Chain
-- statement:
--   Definitions and structural lemmas for Grushko Reduction Chain, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReductionChain.lean

import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
namespace MarshallHall
namespace GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
def HasSafeNullFold : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] [qV : Quiver.{0, 0} V]
    [hV : HasInvolutiveReverse V]
    [hHom : ∀ a b : V, Fintype (a ⟶ b)]
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n),
    ReverseFree (V := V) → M.IsGenerating → M.WeaklyConnected →
      Fintype.card (AllArrow (V := V)) ≤
        2 * (n + Fintype.card V - 1) →
      1 < Fintype.card V →
      ∃ v : V, v ≠ M.base ∧
        ∃ p : @Quiver.Path (Symmetrify V)
            (@Quiver.symmetrifyQuiver V qV)
            (show Symmetrify V from M.base) (show Symmetrify V from v),
          M.labeling.symmPathRead p = 1 ∧
          ∃ c : Symmetrify V,
            ∃ e : @Quiver.Hom (Symmetrify V)
              (@Quiver.symmetrifyQuiver V qV)
              (show Symmetrify V from M.base) c,
            ∃ q : @Quiver.Path (Symmetrify V)
              (@Quiver.symmetrifyQuiver V qV) c
              (show Symmetrify V from v),
              p = e.toPath.comp q ∧
                foldSymmPathAvoid (symmOrientedArrow e) q
def HasGeometricallySimpleNullPath : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] [qV : Quiver.{0, 0} V]
    [hV : HasInvolutiveReverse V]
    [hHom : ∀ a b : V, Fintype (a ⟶ b)]
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n),
    M.IsGenerating → M.WeaklyConnected →
      1 < Fintype.card V →
      ∃ v : V, v ≠ M.base ∧
        ∃ p : @Quiver.Path (Symmetrify V)
            (@Quiver.symmetrifyQuiver V qV)
            (show Symmetrify V from M.base) (show Symmetrify V from v),
          M.labeling.symmPathRead p = 1 ∧
          GeometricallySimple (qV := qV) p
end GeneralGrushko
end MarshallHall


