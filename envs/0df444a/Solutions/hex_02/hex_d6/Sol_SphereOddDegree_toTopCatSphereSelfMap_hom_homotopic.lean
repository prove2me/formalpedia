-- Prove2me | solution 1 for SphereOddDegree.toTopCatSphereSelfMap_hom_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:29:58.991257+00:00
-- url     : https://prove2.me/submissions/d271c4cd-f089-48c1-a050-1f5aa4a902dc

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Theorems.hex_b7.hex_8b.Thm_SphereOddDegree_degreeRingEquivOfIso_apply
import Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_c1.hex_af.Thm_SphereOddDegree_toTopCatSphereMap_apply
import Theorems.hex_aa.hex_91.Thm_SphereOddDegree_toTopCatSphereMap_id
import Theorems.hex_6c.hex_5a.Thm_SphereOddDegree_topCatSphereHomeomorph_apply
import Theorems.hex_a2.hex_16.Thm_SphereOddDegree_topCatSphereHomeomorph_symm_apply
import Theorems.hex_94.hex_48.Thm_SphereOddDegree_topCatSphereIso_hom_apply
import Theorems.hex_c0.hex_dd.Thm_SphereOddDegree_topCatSphereIso_inv_apply
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.toTopCatSphereMap_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_id
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_apply
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_symm_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_hom_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_inv_apply


attribute [local simp] SphereOddDegree.degreeRingEquivOfIso_apply
attribute [local simp] SphereOddDegree.degreeOfIso_id

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} {f g : C(Sphere n, Sphere n)}
    (h : ContinuousMap.Homotopic f g) :
    ContinuousMap.Homotopic (toTopCatSphereSelfMap f).hom (toTopCatSphereSelfMap g).hom := by
  have e : ∀ k : C(Sphere n, Sphere n),
      (toTopCatSphereSelfMap k).hom
        = ((topCatSphereIso n).inv.hom).comp
            (k.comp ((topCatSphereIso n).hom.hom)) := by
    intro k
    simp [toTopCatSphereSelfMap, TopCat.hom_comp, ContinuousMap.comp_assoc]
  rw [e f, e g]
  exact (ContinuousMap.Homotopic.refl _).comp
    (h.comp (ContinuousMap.Homotopic.refl _))
end SphereOddDegree
