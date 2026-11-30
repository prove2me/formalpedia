-- Prove2me | solution 1 for SphereOddDegree.inducedOnTopHomology_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:39:06.998988+00:00
-- url     : https://prove2.me/submissions/6c4ce939-95e5-411c-a3c0-9581271fa595

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Theorems.hex_e7.hex_cd.Thm_SphereOddDegree_toTopCatSphereSelfMap_comp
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



set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (f g : C(Sphere n, Sphere n)) :
    inducedOnTopHomology (g.comp f)
      = inducedOnTopHomology f ≫ inducedOnTopHomology g := by
  simp [inducedOnTopHomology, toTopCatSphereSelfMap_comp]
end SphereOddDegree
