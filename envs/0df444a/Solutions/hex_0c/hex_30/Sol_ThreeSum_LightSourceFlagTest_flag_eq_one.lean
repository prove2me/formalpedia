-- Prove2me | solution 1 for ThreeSum.LightSourceFlagTest.flag_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:07:22.332097+00:00
-- url     : https://prove2.me/submissions/3c11c6a2-3074-455d-8ab6-6a5e8e74df9a

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Definitions.hex_39.hex_07.Def_Submission_ThreeSum_LightSourceFlagTest
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast



set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceFlagTest
open Light
namespace ThreeSum.LightSourceFlagTest
theorem _root_.solution (card required count cap : ℕ) :
    flag card required count cap=1 ↔ card=required ∧ count≤cap := by
  unfold flag
  split <;> simp_all
end ThreeSum.LightSourceFlagTest
