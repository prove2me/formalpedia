-- Prove2me | solution 1 for ThreeSum.TernaryExtensionEncoding.signed_lift_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:54:57.269516+00:00
-- url     : https://prove2.me/submissions/cd5a816d-df07-4ca4-a876-82c53cefa6d8

import Definitions.hex_26.hex_fb.Def_Submission_ThreeSum_TernaryExtensionSearchCorrect
import Definitions.hex_1b.hex_f0.Def_Submission_ThreeSum_TernaryOriginalRowMenu
import Definitions.hex_1b.hex_07.Def_Submission_ThreeSum_LightExtensionSeedRow
import Definitions.hex_54.hex_3a.Def_Submission_ThreeSum_LightNaturalDot
import Definitions.hex_79.hex_70.Def_Submission_ThreeSum_TernaryExtensionSeedSemantics
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_bf.hex_62.Thm_ThreeSum_LightPolynomialCoefficient_raw_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightPolynomialCoefficient.raw_zero



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryExtensionEncoding
open Polynomial Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3000000
attribute [local instance] ThreeSum.TernaryExtensionEncoding._p2m_local_instance_7138b7e7ca_12
variable {f : (ZMod p)[X]}
variable [Fact (Irreducible f)] [Fintype (AdjoinRoot f)]
namespace ThreeSum.TernaryExtensionEncoding
theorem _root_.solution (z : ℤ) (hz : 0≤z+(p : ℤ)) :
    (((z+(p : ℤ)).toNat : ℕ) : ZMod p)=(z : ZMod p) := by
  have he : (((z+(p : ℤ)).toNat : ℕ) : ℤ)=z+(p : ℤ) := Int.toNat_of_nonneg hz
  have hh := congrArg (fun a : ℤ => (a : ZMod p)) he
  simpa only [Int.cast_natCast,Int.cast_add,ZMod.natCast_self,add_zero] using hh
end ThreeSum.TernaryExtensionEncoding
