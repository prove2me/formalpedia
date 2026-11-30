-- Prove2me | solution 1 for ThreeSum.LightMaskBits.bit_decode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:21:28.44954+00:00
-- url     : https://prove2.me/submissions/bcc89aba-b38f-4c2d-94f1-2d438e49c3e7

import Definitions.hex_d8.hex_a7.Def_Submission_ThreeSum_LightMaskErase
import Definitions.hex_c0.hex_68.Def_Submission_ThreeSum_MaskDecode
import Definitions.hex_2c.hex_8b.Def_Submission_ThreeSum_LightMaskBits
import Theorems.hex_02.hex_58.Thm_ThreeSum_LightMaskBits_bit_subsetMask
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_91.hex_0f.Thm_ThreeSum_MaskDecode_subsetMask_decode
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero



set_option autoImplicit false
open ThreeSum ThreeSum.LightMaskBits
open Light LightSubsetAddress MaskErase
namespace ThreeSum.LightMaskBits
theorem _root_.solution {L m : ℕ} (hm : m < 2^L) (j : Fin L) :
    bit L m j.val = if j ∈ MaskDecode.decode L m then 1 else 0 := by
  simpa only [MaskDecode.subsetMask_decode hm] using bit_subsetMask (MaskDecode.decode L m) j
end ThreeSum.LightMaskBits
