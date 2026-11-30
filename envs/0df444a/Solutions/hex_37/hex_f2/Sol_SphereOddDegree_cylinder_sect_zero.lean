-- Prove2me | solution 1 for SphereOddDegree.cylinder_sect_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:33.044712+00:00
-- url     : https://prove2.me/submissions/1c92ef4f-c5a2-4418-80bf-a7aae18632ff

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Analysis.Convex.StdSimplex
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
import Theorems.hex_0e.hex_9a.Thm_SphereOddDegree_homotopyMap_zero
import Theorems.hex_6f.hex_d0.Thm_SphereOddDegree_edge_vtx_zero
import Theorems.hex_f4.hex_fa.Thm_SphereOddDegree_lift_const_comp_iso_inv

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology Simplicial
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    sect X 0 ≫ cylinder H = TopCat.toSSet.map f := by
  unfold cylinder sect;
  convert congr_arg ( fun x => x ≫ TopCat.toSSet.map ( homotopyMap H ) ) ( lift_const_comp_iso_inv X 0 ) using 1;
  · simp +decide [ ← Category.assoc, ← edge_vtx_zero ];
  · rw [ ← Functor.map_comp, homotopyMap_zero ]
end SphereOddDegree
