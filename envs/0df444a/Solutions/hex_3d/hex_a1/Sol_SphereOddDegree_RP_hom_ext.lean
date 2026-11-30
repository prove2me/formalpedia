-- Prove2me | solution 1 for SphereOddDegree.RP.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:57:43.288169+00:00
-- url     : https://prove2.me/submissions/686710ca-59a4-414b-ac96-f6cd727110c9

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_e1.hex_b0.Thm_SphereOddDegree_RP_ind
import Theorems.hex_22.hex_93.Thm_P2M_SphereOddDegree_RP_ind__c33c09979074
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal


attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.proj_antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
namespace RP
theorem _root_.solution {n : ℕ} {β : Type*} [TopologicalSpace β]
    {f g : C(RP n, β)} (h : ∀ x : Sphere n, f (proj n x) = g (proj n x)) :
    f = g :=
  ContinuousMap.ext (RP.ind h)
end RP
end SphereOddDegree
