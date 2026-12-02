-- Prove2me | solution 1 for GraphCoveringTheory.freeGroupoid_end_free_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:04:42.769772+00:00
-- url     : https://prove2.me/submissions/5945187c-96f2-4aca-a083-d39c90fe94b4

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
import Theorems.hex_80.hex_e4.Thm_GraphCoveringTheory_generatorComplement_card

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory
namespace GraphCoveringTheory
theorem _root_.solution (G : Type u) [Groupoid G]
    [IsFreeGroupoid G] [IsConnected G]
    [Fintype (IsFreeGroupoid.Generators G)]
    [∀ a b : IsFreeGroupoid.Generators G, Fintype (a ⟶ b)] (r : G) :
    Nonempty (FreeGroupBasis (Fin
      (Fintype.card (Quiver.Total (IsFreeGroupoid.Generators G)) + 1 -
        Fintype.card (IsFreeGroupoid.Generators G))) (End r)) := by
  let T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G)) :=
    @geodesicSubtree
      (Symmetrify (IsFreeGroupoid.Generators G))
      (Quiver.symmetrifyQuiver (IsFreeGroupoid.Generators G))
      (show Symmetrify (IsFreeGroupoid.Generators G) from r)
      (@IsFreeGroupoid.generators_connected G _ _ _ r)
  letI : Arborescence T := @Quiver.geodesicArborescence
    (Symmetrify (IsFreeGroupoid.Generators G)) _
    (show Symmetrify (IsFreeGroupoid.Generators G) from r)
    (@IsFreeGroupoid.generators_connected G _ _ _ r)
  let X := generatorComplement G T
  letI : Fintype X :=
    FiniteGraphFreeGroup.setSubtypeFintype _
  have hroot : (show G from root T) = r := by
    rfl
  let B : FreeGroupBasis X (End r) := by
    rw [← hroot]
    simpa [X, generatorComplement] using (FiniteGraphFreeGroup.spanningTreeBasis T)
  have hcard := generatorComplement_card G T
  let eX : X ≃ Fin
      (Fintype.card (Quiver.Total (IsFreeGroupoid.Generators G)) + 1 -
        Fintype.card (IsFreeGroupoid.Generators G)) :=
    hcard ▸ Fintype.equivFin X
  exact ⟨B.reindex eX⟩
end GraphCoveringTheory
