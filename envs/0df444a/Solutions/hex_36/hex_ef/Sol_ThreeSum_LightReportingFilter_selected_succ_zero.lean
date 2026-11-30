-- Prove2me | solution 1 for ThreeSum.LightReportingFilter.selected_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:42:11.589361+00:00
-- url     : https://prove2.me/submissions/a94d7bf2-6293-4a27-8a61-9e78356ceaf9

import Definitions.hex_86.hex_9e.Def_Submission_ThreeSum_LightReportingAffine
import Definitions.hex_ed.hex_e2.Def_Submission_ThreeSum_LightReportingFilter
import Theorems.hex_ef.hex_1b.Thm_ThreeSum_LightReportingFilter_selected_zero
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


attribute [local simp] ThreeSum.LightReportingFilter.selected_zero

set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingFilter
open Light
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightReportingFilter
theorem _root_.solution (count : ℕ → ℕ) (j : ℕ) (hj : count j = 0) :
    selected count (j+1) = selected count j := by
  simp [selected,List.range_succ,List.filter_append,hj]
end ThreeSum.LightReportingFilter
