-- Prove2me | Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
-- name    : MarshallHall_GrushkoFull
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:28:50.550561+00:00
-- url     : https://prove2.me/theorems/b66d53a8-d232-5f91-b488-2c44b63e9b45
-- title:
--   Grushko Full
-- statement:
--   Definitions and structural lemmas for Grushko Full, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean

import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
namespace MarshallHall
namespace GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
def symmArrowHom {a b : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b) :
    @Quiver.Hom V qV (show V from a) (show V from b) :=
  match e with
  | Sum.inl f => f
  | Sum.inr f => Quiver.reverse f
def ordinaryPathOfSymm : ∀ {a b : Symmetrify V},
    @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b →
      @Quiver.Path V qV (show V from a) (show V from b)
  | _, _, Path.nil => Path.nil
  | _, _, Path.cons p e =>
      (ordinaryPathOfSymm p).comp (symmArrowHom e).toPath
def rerootMarkedGraph {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {r : V} (t : @Quiver.Path V qV M.base r) :
    @MarkedBinaryGraph G H V _ _ qV hV n :=
  { base := r
    labeling := M.labeling
    loops := fun i => t.reverse.comp ((M.loops i).comp t) }
def HasReducedNullFold : Prop :=
  ∀ (n : ℕ) (W : Type) [Fintype W] [qW : Quiver.{0, 0} W]
    [hW : HasInvolutiveReverse W]
    [hHomW : ∀ a b : W, Fintype (@Quiver.Hom W qW a b)]
    (M : MarkedBinaryGraph (G := G) (H := H) (V := W) n),
    ReverseFree (V := W) → M.IsGenerating → M.WeaklyConnected →
      Fintype.card (AllArrow (V := W)) ≤
        2 * (n + Fintype.card W - 1) →
      1 < Fintype.card W →
      ∃ U : Type,
      ∃ hFU : Fintype U,
      ∃ qU : Quiver.{0, 0} U,
      ∃ hU : @HasInvolutiveReverse U qU,
      ∃ hHomU : ∀ a b : U, Fintype (@Quiver.Hom U qU a b),
        letI : Fintype U := hFU
        letI : Quiver U := qU
        letI : HasInvolutiveReverse U := hU
        letI (a b : U) : Fintype (a ⟶ b) := hHomU a b
        ∃ N : @MarkedBinaryGraph G H U _ _ qU hU n,
          Fintype.card U < Fintype.card W ∧
          @ReverseFree U qU hU ∧
          @MarkedBinaryGraph.IsGenerating n G H U _ _ qU hU N ∧
          @MarkedBinaryGraph.WeaklyConnected n G H U _ _ qU hU N ∧
          Fintype.card (@AllArrow U qU) ≤
            2 * (n + Fintype.card U - 1)
end GeneralGrushko
end MarshallHall


