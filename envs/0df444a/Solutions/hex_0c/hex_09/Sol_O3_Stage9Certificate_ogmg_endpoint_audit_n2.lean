-- Prove2me | solution 1 for O3.Stage9Certificate.ogmg_endpoint_audit_n2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:09.386164+00:00
-- url     : https://prove2.me/submissions/4d01e4e7-6695-430f-9b10-0c4ba2c69144

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Theorems.hex_a6.hex_dd.Thm_O3_Stage9Certificate_auditP_terminal
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_65.hex_94.Thm_O3_stage9Theta_ordinary_equation
import Theorems.hex_4f.hex_e9.Thm_O3_stage9Theta_special_equation
attribute [local simp] O3.stage9Theta_endpoint



set_option autoImplicit true
open O3
open O3.Stage9Certificate
namespace O3.Stage9Certificate
theorem _root_.solution (g : ℕ → ℝ) :
    stage9Theta 2 2 = 1 ∧
      stage9Theta 2 0 ^ 2 - stage9Theta 2 0 =
        2 * stage9Theta 2 1 ^ 2 ∧
      stage9Theta 2 1 ^ 2 - stage9Theta 2 1 = stage9Theta 2 2 ^ 2 ∧
      auditP 2 g 3 = g 2 := by
  exact ⟨stage9Theta_endpoint (by omega),
    stage9Theta_special_equation (by omega),
    stage9Theta_ordinary_equation (by omega) (by omega),
    auditP_terminal (by omega) g⟩
end O3.Stage9Certificate
