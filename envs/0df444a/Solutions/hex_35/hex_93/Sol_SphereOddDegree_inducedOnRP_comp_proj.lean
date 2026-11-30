-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_comp_proj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:46:57.065231+00:00
-- url     : https://prove2.me/submissions/d4762e82-4216-46d0-880b-9ffab8451852

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_e1.hex_b0.Thm_SphereOddDegree_RP_ind
import Theorems.hex_22.hex_93.Thm_P2M_SphereOddDegree_RP_ind__c33c09979074
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_c4.hex_d6.Thm_SphereOddDegree_inducedOnRP_comm
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal


attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local ext] SphereOddDegree.RP.hom_ext
attribute [local simp] SphereOddDegree.inducedOnRP_proj

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
  {n : ℕ}
  (f : C(Sphere n, Sphere n))
  (hf : IsOddMap f) :
  (inducedOnRP f hf).comp (proj n) = (proj n).comp f := by
  ext x
  exact inducedOnRP_comm f hf x
end SphereOddDegree
