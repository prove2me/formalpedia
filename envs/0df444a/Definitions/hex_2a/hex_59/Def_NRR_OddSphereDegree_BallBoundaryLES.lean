-- Prove2me | Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES
-- name    : NRR_OddSphereDegree_BallBoundaryLES
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:38:52.243044+00:00
-- url     : https://prove2.me/theorems/2a5914a2-9713-5dee-96e8-ee78ba6dad3b
-- title:
--   Ball Boundary LES
-- statement:
--   Definitions and structural lemmas for Ball Boundary LES, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/BallBoundaryLES.lean

import Definitions.hex_70.hex_75.Def_NRR_OddSphereDegree_ReducedToUnreducedSphereTopHomology
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Theorems.hex_da.hex_ab.Thm_P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_continuousMap_cc6df7b85d44
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_37.hex_57.Thm_P2M_SphereOddDegree_singularHomology__map_comp_83d1e7a52a0b
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_62.hex_66.Thm_SphereOddDegree_SphereOrientationPos_degree_id
import Theorems.hex_af.hex_20.Thm_SphereOddDegree_SphereOrientation_degree_id
import Theorems.hex_47.hex_47.Thm_SphereOddDegree_SphereSuspensionTower_isoSucc_zero
import Theorems.hex_ff.hex_2a.Thm_SphereOddDegree_SphereSuspensionTower_orientation_iso
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
import Theorems.hex_b7.hex_8b.Thm_SphereOddDegree_degreeRingEquivOfIso_apply
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_c1.hex_af.Thm_SphereOddDegree_toTopCatSphereMap_apply
import Theorems.hex_aa.hex_91.Thm_SphereOddDegree_toTopCatSphereMap_id
import Theorems.hex_6c.hex_5a.Thm_SphereOddDegree_topCatSphereHomeomorph_apply
import Theorems.hex_a2.hex_16.Thm_SphereOddDegree_topCatSphereHomeomorph_symm_apply
import Theorems.hex_94.hex_48.Thm_SphereOddDegree_topCatSphereIso_hom_apply
import Theorems.hex_c0.hex_dd.Thm_SphereOddDegree_topCatSphereIso_inv_apply
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.SphereOrientation.degree_id
attribute [local simp] SphereOddDegree.SphereOrientationPos.degree_id
attribute [local simp] SphereOddDegree.SphereSuspensionTower.isoSucc_zero
attribute [local simp] SphereOddDegree.SphereSuspensionTower.orientation_iso
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.degreeOfIso_id
attribute [local simp] SphereOddDegree.degreeRingEquivOfIso_apply
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_id
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_apply
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_symm_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_hom_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_inv_apply


set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
namespace SphereOddDegree
noncomputable def singularHomologyℤ_isoOfHomotopyEquivSpace (k : ℕ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    (singularHomologyℤ k).obj (TopCat.of X) ≅ (singularHomologyℤ k).obj (TopCat.of Y) where
  hom := (singularHomologyℤ k).map (TopCat.ofHom e.toFun)
  inv := (singularHomologyℤ k).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← singularHomologyℤ_map_comp]
    have key := map_singularHomologyℤ_eq_of_homotopic_continuousMap
      (X := TopCat.of X) (Y := TopCat.of X)
      (f := e.invFun.comp e.toFun) (g := ContinuousMap.id X) e.left_inv k
    have h : TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun
        = TopCat.ofHom (e.invFun.comp e.toFun) := rfl
    rw [h, key]
    simp
  inv_hom_id := by
    rw [← singularHomologyℤ_map_comp]
    have key := map_singularHomologyℤ_eq_of_homotopic_continuousMap
      (X := TopCat.of Y) (Y := TopCat.of Y)
      (f := e.toFun.comp e.invFun) (g := ContinuousMap.id Y) e.right_inv k
    have h : TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun
        = TopCat.ofHom (e.toFun.comp e.invFun) := rfl
    rw [h, key]
    simp
abbrev Disk (n : ℕ) : Type :=
  ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ))
instance instContractibleSpaceDisk (n : ℕ) : ContractibleSpace (Disk n) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).contractibleSpace
    ⟨0, by simp⟩
end SphereOddDegree


