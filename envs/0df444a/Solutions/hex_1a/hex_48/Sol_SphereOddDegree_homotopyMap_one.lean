-- Prove2me | solution 1 for SphereOddDegree.homotopyMap_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:45:38.513024+00:00
-- url     : https://prove2.me/submissions/04eb7a69-eb0d-45c9-b530-d8eedb03fcfc

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Analysis.Convex.StdSimplex
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology Simplicial
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    Limits.prod.lift (𝟙 X) (constI X 1) ≫ homotopyMap H = g := by
  ext x
  have hfst :
      (Limits.prod.fst (X := X) (Y := unitI))
          ((Limits.prod.lift (𝟙 X) (constI X 1)) x) = x := by
    change ((Limits.prod.lift (𝟙 X) (constI X 1) ≫ Limits.prod.fst) : X ⟶ X) x = x
    rw [Limits.prod.lift_fst]
    rfl
  have hsnd :
      (Limits.prod.snd (X := X) (Y := unitI))
          ((Limits.prod.lift (𝟙 X) (constI X 1)) x) = (1 : unitInterval) := by
    change ((Limits.prod.lift (𝟙 X) (constI X 1) ≫ Limits.prod.snd) : X ⟶ unitI) x =
      (1 : unitInterval)
    rw [Limits.prod.lift_snd]
    change (1 : unitInterval) = 1
    rfl
  change H.toContinuousMap
      ((Limits.prod.snd (X := X) (Y := unitI))
          ((Limits.prod.lift (𝟙 X) (constI X 1)) x),
       (Limits.prod.fst (X := X) (Y := unitI))
          ((Limits.prod.lift (𝟙 X) (constI X 1)) x)) = g x
  rw [hsnd, hfst]
  exact H.apply_one x
end SphereOddDegree
