-- Prove2me | Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
-- name    : NRR_OddSphereDegree_SphereTopHomology
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:01:15.727928+00:00
-- url     : https://prove2.me/theorems/614289fc-160a-5cf7-b4c6-c9353bc7e851
-- title:
--   Sphere Top Homology
-- statement:
--   Definitions and structural lemmas for Sphere Top Homology, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomology.lean

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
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
open CategoryTheory AlgebraicTopology
noncomputable section
namespace SphereOddDegree
noncomputable abbrev sphereHomologyℤ (k n : ℕ) : ModuleCat.{0} ℤ :=
  (singularHomologyℤ k).obj (TopCat.sphere.{0} n)
noncomputable abbrev sphereTopHomologyℤ (n : ℕ) : ModuleCat.{0} ℤ :=
  sphereHomologyℤ n n
noncomputable def sphereModelHomologyIso (k n : ℕ) :
    sphereHomologyℤ k n ≅ (singularHomologyℤ k).obj (TopCat.of (Sphere n)) :=
  (singularHomologyℤ k).mapIso (topCatSphereIso n)
instance instFiniteSphereZero : Finite (Sphere 0) := by
  have p : Sphere 0 := ⟨EuclideanSpace.single 0 1, by norm_num [EuclideanSpace.norm_eq]⟩
  apply Finite.of_surjective (fun b : Bool => if b then p else -p)
  intro y
  rcases sphere_zero_eq_or_neg y p with h | h
  · exact ⟨true, by simp [h]⟩
  · exact ⟨false, by simp [h]⟩
instance instTotallyDisconnectedTopCatSphereZero :
    TotallyDisconnectedSpace (TopCat.sphere.{0} 0 : Type) :=
  (topCatSphereHomeomorph 0).symm.totallyDisconnectedSpace
abbrev SphereTopHomologyIso (n : ℕ) : Type :=
  sphereTopHomologyℤ n ≅ ModuleCat.of ℤ ℤ
def sphereTopHomologyIso_of_modelIso {n : ℕ}
    (e : (singularHomologyℤ n).obj (TopCat.of (Sphere n)) ≅ ModuleCat.of ℤ ℤ) :
    SphereTopHomologyIso n :=
  (sphereModelHomologyIso n n).trans e
def modelIso_of_sphereTopHomologyIso {n : ℕ} (e : SphereTopHomologyIso n) :
    (singularHomologyℤ n).obj (TopCat.of (Sphere n)) ≅ ModuleCat.of ℤ ℤ :=
  (sphereModelHomologyIso n n).symm.trans e
structure SphereOrientation where
  /-- The identification `Hₙ(Sⁿ; ℤ) ≅ ℤ` in dimension `n`. -/
  iso : ∀ n, SphereTopHomologyIso n
namespace SphereOrientation
variable (o : SphereOrientation)
def degree {n : ℕ} (f : C(Sphere n, Sphere n)) : ℤ :=
  degreeOfIso (o.iso n) f
end SphereOrientation
end SphereOddDegree


