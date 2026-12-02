-- Prove2me | solution 1 for FiniteGraphFreeGroup.graph_tree_edge_count_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:03:12.59245+00:00
-- url     : https://prove2.me/submissions/2c217867-ed00-4ab8-8777-7db0ef46851a

import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
import Theorems.hex_19.hex_3e.Thm_FiniteGraphFreeGroup_graphFundamentalGroupBasis_repr_apply
import Theorems.hex_e2.hex_5a.Thm_FiniteGraphFreeGroup_graphFundamentalGroupRootEquiv_refl
import Theorems.hex_e4.hex_01.Thm_FiniteGraphFreeGroup_symmetrified_tree_set_card

attribute [local simp] FiniteGraphFreeGroup.graphFundamentalGroupBasis_repr_apply
attribute [local simp] FiniteGraphFreeGroup.graphFundamentalGroupRootEquiv_refl

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    vertexCount (V := V) - 1 ≤ edgeCount (V := V) := by
  classical
  let G := IsFreeGroupoid.Generators (Quiver.FreeGroupoid V)
  let T := graphTree root
  let S : Set (Quiver.Total G) :=
    wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)
  letI : Fintype S := setSubtypeFintype S
  have hGcard : Fintype.card G = Fintype.card V :=
    Fintype.card_congr generatorObjEquiv
  have hS : Fintype.card S = Fintype.card V - 1 := by
    letI : Arborescence (graphTree root) :=
      @geodesicArborescence
        (Symmetrify (IsFreeGroupoid.Generators (Quiver.FreeGroupoid V)))
        (Quiver.symmetrifyQuiver (IsFreeGroupoid.Generators (Quiver.FreeGroupoid V)))
        ((Quiver.FreeGroupoid.of V).obj root)
        (rootedConnectedFree root)
    have hS' := symmetrified_tree_set_card T
    rw [hGcard] at hS'
    simpa [S, T] using hS'
  have htotal : Fintype.card (Quiver.Total G) = Fintype.card (Quiver.Total V) :=
    Fintype.card_congr generatorTotalEquiv
  have hle : Fintype.card S ≤ Fintype.card (Quiver.Total G) :=
    Fintype.card_subtype_le _
  change Fintype.card V - 1 ≤ Fintype.card (Quiver.Total V)
  rw [← hS, ← htotal]
  exact hle
end FiniteGraphFreeGroup
