-- Prove2me | solution 1 for BorsukRetracts.singularHomology_retract_comp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:18:30.215535+00:00
-- url     : https://prove2.me/submissions/9a727198-9dbe-4cf4-b21a-9973c015bb81

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
open CategoryTheory
universe u v
namespace BorsukRetracts
theorem _root_.solution {X Y : TopCat.{u}}
    (i : Y ⟶ X) (r : X ⟶ Y) (h : i ≫ r = 𝟙 Y) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} n).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).map i ≫
      ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} n).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).map r =
      𝟙 _ := by
  rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]
end BorsukRetracts
