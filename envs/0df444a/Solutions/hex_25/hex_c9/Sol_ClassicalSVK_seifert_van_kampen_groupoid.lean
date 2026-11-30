-- Prove2me | solution 1 for ClassicalSVK.seifert_van_kampen_groupoid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T09:01:10.279376+00:00
-- url     : https://prove2.me/submissions/d22a80bf-f22a-4623-94b2-f0d84ed0f8e5

import Definitions.hex_03.hex_a7.Def_ClassicalSVK_Pushout
import Definitions.hex_fe.hex_5a.Def_ClassicalSVK_Solution
import Theorems.hex_ca.hex_36.Thm_ClassicalSVK_classicalOpenCoverPushout


set_option autoImplicit true
universe u v
noncomputable section
open CategoryTheory
open ClassicalSVK
namespace ClassicalSVK
theorem _root_.solution : completeStatement := by
  intro X _ U V hU hV hUV
  exact classicalOpenCoverPushout U V hU hV hUV
end ClassicalSVK
