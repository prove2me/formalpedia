-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_unique_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:47:44.15828+00:00
-- url     : https://prove2.me/submissions/817e200c-bc87-4996-a08a-71debfd71b29

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_e1.hex_b0.Thm_SphereOddDegree_RP_ind
import Theorems.hex_22.hex_93.Thm_P2M_SphereOddDegree_RP_ind__c33c09979074
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_14.hex_35.Thm_SphereOddDegree_inducedOnRP_unique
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
  {f : C(Sphere n, Sphere n)}
  (hf : IsOddMap f)
  {g : C(RP n, RP n)}
  (hg : g.comp (proj n) = (proj n).comp f) :
  g = inducedOnRP f hf := by
  apply inducedOnRP_unique hf
  intro x
  have hfun := congrArg (fun h : C(Sphere n, RP n) => h x) hg
  simpa using hfun
end SphereOddDegree
