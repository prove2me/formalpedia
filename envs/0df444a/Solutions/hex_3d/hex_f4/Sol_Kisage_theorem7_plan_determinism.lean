-- Prove2me | solution 1 for Kisage.theorem7_plan_determinism
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:08:36.275948+00:00
-- url     : https://prove2.me/submissions/9abd163a-4fb7-45d1-8ec2-853cb8b021a9

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (inp₁ inp₂ : PathInput) (m₁ m₂ : Mode)
    (hInp : inp₁ = inp₂) (hMode : m₁ = m₂) :
    planPath inp₁ m₁ = planPath inp₂ m₂ := by
  subst hInp hMode
  rfl
end Kisage
