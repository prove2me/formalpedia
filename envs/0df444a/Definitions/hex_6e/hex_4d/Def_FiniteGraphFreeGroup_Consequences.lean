-- Prove2me | Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
-- name    : FiniteGraphFreeGroup_Consequences
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T14:01:56.025079+00:00
-- url     : https://prove2.me/theorems/6e4da587-bc30-55e7-9f56-7210d085a1ab
-- title:
--   Consequences
-- statement:
--   Definitions and structural lemmas for Consequences, from Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz (Arthur742Ramos/GraphCoveringTheory; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Schreier index formula via finite covering graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Consequences.lean

import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Theorems.hex_ae.hex_29.Thm_FiniteGraphFreeGroup_graphGeneratorSet_card

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
namespace FiniteGraphFreeGroup
noncomputable def graphCycleBasisIndexEquiv {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    graphGeneratorSet root ≃ Fin (cycleRank (V := V)) := by
  change graphGeneratorSet root ≃
    Fin (edgeCount (V := V) + 1 - vertexCount (V := V))
  exact (graphGeneratorSet_card root) ▸ Fintype.equivFin (graphGeneratorSet root)
noncomputable def graphFundamentalGroupBasis {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    FreeGroupBasis (graphGeneratorSet root) (graphFundamentalGroup root) := by
  letI : Arborescence (graphTree root) :=
    @geodesicArborescence
      (Symmetrify (IsFreeGroupoid.Generators (Quiver.FreeGroupoid V)))
      (Quiver.symmetrifyQuiver (IsFreeGroupoid.Generators (Quiver.FreeGroupoid V)))
      ((Quiver.FreeGroupoid.of V).obj root)
      (rootedConnectedFree root)
  simpa [graphGeneratorSet] using!
    (spanningTreeBasis (graphTree root))
noncomputable def graphFundamentalGroupEquiv {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    graphFundamentalGroup root ≃* FreeGroup (Fin (cycleRank (V := V))) := by
  exact (graphFundamentalGroupBasis root).reindex
    (graphCycleBasisIndexEquiv root) |>.repr
noncomputable def graphFundamentalGroupRootEquiv {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V]
    (root₁ root₂ : V) :
    graphFundamentalGroup root₁ ≃* graphFundamentalGroup root₂ :=
  (graphFundamentalGroupEquiv root₁).trans (graphFundamentalGroupEquiv root₂).symm
noncomputable def graphFundamentalGroupAbelianizationEquiv
    {V : Type u} [Quiver.{u} V] [Fintype V] [FiniteQuiver V]
    [WeaklyConnected V] (root : V) :
    Abelianization (graphFundamentalGroup root) ≃*
      Abelianization (FreeGroup (Fin (cycleRank (V := V)))) :=
  (graphFundamentalGroupEquiv root).abelianizationCongr
noncomputable def graphFundamentalGroupFreeAbelianizationEquiv
    {V : Type u} [Quiver.{u} V] [Fintype V] [FiniteQuiver V]
    [WeaklyConnected V] (root : V) :
    Additive (Abelianization (graphFundamentalGroup root)) ≃+
      FreeAbelianGroup (Fin (cycleRank (V := V))) :=
  MulEquiv.toAdditive (graphFundamentalGroupAbelianizationEquiv root)
end FiniteGraphFreeGroup


