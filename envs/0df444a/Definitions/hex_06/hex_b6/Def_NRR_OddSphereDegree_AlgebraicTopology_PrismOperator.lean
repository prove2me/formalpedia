-- Prove2me | Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
-- name    : NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:45:32.579432+00:00
-- url     : https://prove2.me/theorems/06b6f4bc-5a5f-5ee5-87fa-b269a8e14c0d
-- title:
--   Prism Operator
-- statement:
--   Definitions and structural lemmas for Prism Operator, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Analysis.Convex.StdSimplex
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology Simplicial
namespace SphereOddDegree
noncomputable abbrev unitI : TopCat.{0} := TopCat.of unitInterval
noncomputable instance singularPreservesLimits : Limits.PreservesLimits TopCat.toSSet.{0} :=
  sSetTopAdj.rightAdjoint_preservesLimits
noncomputable def constI (X : TopCat.{0}) (t : unitInterval) : X ⟶ unitI :=
  TopCat.ofHom (ContinuousMap.const _ t)
noncomputable def edgeCM : C(stdSimplex ℝ (Fin (1 + 1)), unitI) :=
  ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
noncomputable def edge : Δ[1] ⟶ TopCat.toSSet.obj unitI :=
  SSet.yonedaEquiv.symm
    ((unitI.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1))).symm edgeCM)
noncomputable def vtx (Z : SSet.{0}) (j : Fin 2) : Z ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)
noncomputable def homotopyMap {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) : X ⨯ unitI ⟶ Y :=
  TopCat.ofHom
    { toFun := fun p => H.toContinuousMap
        ((Limits.prod.snd (X := X) (Y := unitI)) p, (Limits.prod.fst (X := X) (Y := unitI)) p)
      continuous_toFun := by
        apply H.toContinuousMap.continuous.comp
        exact ((Limits.prod.snd (X := X) (Y := unitI)).hom.continuous).prodMk
          ((Limits.prod.fst (X := X) (Y := unitI)).hom.continuous) }
noncomputable def cylinder {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    TopCat.toSSet.obj X ⨯ Δ[1] ⟶ TopCat.toSSet.obj Y :=
  Limits.prod.map (𝟙 (TopCat.toSSet.obj X)) edge ≫
    (PreservesLimitPair.iso TopCat.toSSet X unitI).inv ≫
    TopCat.toSSet.map (homotopyMap H)
noncomputable def sect (X : TopCat.{0}) (j : Fin 2) :
    TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj X ⨯ Δ[1] :=
  Limits.prod.lift (𝟙 (TopCat.toSSet.obj X)) (vtx (TopCat.toSSet.obj X) j)
end SphereOddDegree


