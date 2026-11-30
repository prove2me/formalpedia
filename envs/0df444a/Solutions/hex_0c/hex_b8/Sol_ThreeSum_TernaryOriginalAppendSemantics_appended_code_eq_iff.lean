-- Prove2me | solution 1 for ThreeSum.TernaryOriginalAppendSemantics.appended_code_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:21:06.984401+00:00
-- url     : https://prove2.me/submissions/e6ffc36e-2f9a-4f58-b4d1-f8116eaeec02

import Definitions.hex_50.hex_0a.Def_Submission_ThreeSum_TernaryOriginalKeyCodes
import Definitions.hex_cc.hex_53.Def_Submission_ThreeSum_TernaryOriginalCollisions
import Definitions.hex_cf.hex_a8.Def_Submission_ThreeSum_TernaryOriginalAppendSemantics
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
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_a0.hex_d9.Thm_ThreeSum_TernarySignedDigits_carryNat_zero
import Theorems.hex_42.hex_e9.Thm_ThreeSum_TernarySignedReduction_mem_carryCatalog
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
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernarySignedDigits.carryNat_zero
attribute [local simp] ThreeSum.TernarySignedReduction.mem_carryCatalog



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryOriginalAppendSemantics
open Finset TernaryOriginalRowMenu TernaryExtensionEncoding
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
set_option maxHeartbeats 3000000
namespace ThreeSum.TernaryOriginalAppendSemantics
theorem _root_.solution {r : ℕ} (a b : Fin r→ZMod p) (x y : ZMod p) :
    coefficientCode (appendVector a x)=coefficientCode (appendVector b y) ↔ a=b ∧ x=y := by
  rw [(coefficientCode_injective (r+1)).eq_iff]
  constructor
  · intro he
    refine ⟨funext (fun j => by simpa [appendVector] using congrFun he j.castSucc),?_⟩
    simpa [appendVector] using congrFun he (Fin.last r)
  · rintro ⟨rfl,rfl⟩
    rfl
end ThreeSum.TernaryOriginalAppendSemantics
