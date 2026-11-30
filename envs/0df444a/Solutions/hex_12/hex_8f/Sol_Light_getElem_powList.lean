-- Prove2me | solution 1 for Light.getElem_powList
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:39:46.944766+00:00
-- url     : https://prove2.me/submissions/89abc667-d0ba-4c00-918d-f428f8492bb0

module
public import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
public import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
public import Mathlib.Data.Int.SuccPred
public import Definitions.hex_1b.hex_0c.Def_Submission_ThreeSumApsp_Lang_Lib_PowTable
public import Theorems.hex_1a.hex_92.Thm_Light_length_powList
public import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
public import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
public import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
public import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
public import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast


attribute [local simp] Light.length_powList

set_option autoImplicit false
public section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
namespace Light
theorem _root_.solution {b L j : ℕ} (h : j < (powList b L).length) :
    (powList b L)[j] = ((b ^ j : ℕ) : ℤ) := by
  simp [powList]
end Light
