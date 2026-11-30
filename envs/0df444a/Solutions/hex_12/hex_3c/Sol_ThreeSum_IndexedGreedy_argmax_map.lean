-- Prove2me | solution 1 for ThreeSum.IndexedGreedy.argmax_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:06:35.300633+00:00
-- url     : https://prove2.me/submissions/1803c53a-1d19-499a-816d-7d8c4760d22c

import Definitions.hex_eb.hex_65.Def_Submission_ThreeSum_Greedy
import Definitions.hex_45.hex_dd.Def_Submission_ThreeSum_LightMinimum
import Definitions.hex_3d.hex_f2.Def_Submission_ThreeSum_IndexedGreedy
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
open ThreeSum ThreeSum.IndexedGreedy
open LightMinimum
namespace ThreeSum.IndexedGreedy
theorem _root_.solution {α β : Type*} (g : α → β) (f : β → ℕ) (xs : List α) :
    (xs.map g).argmax f = (xs.argmax (f ∘ g)).map g := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.map_append,List.map_singleton,List.argmax_concat,ih,List.argmax_concat]
    cases h : xs.argmax (f ∘ g) with
    | none => rfl
    | some y =>
      simp only [Option.map_some,Function.comp_apply]
      split <;> rfl
end ThreeSum.IndexedGreedy
