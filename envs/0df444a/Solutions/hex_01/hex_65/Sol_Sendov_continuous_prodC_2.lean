-- Prove2me | solution 2 for Sendov.continuous_prodC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:55:14.839657+00:00
-- url     : https://prove2.me/submissions/f422e028-420f-4751-8f3f-02976b025bb4

import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_91.hex_96.Def_Sendov_Analytic_Maclaurin
import Definitions.hex_e6.hex_02.Def_Sendov_Analytic_Defect
import Definitions.hex_58.hex_af.Def_Sendov_Common_Quadratic
import Definitions.hex_33.hex_80.Def_Sendov_Analytic_Polar
import Definitions.hex_de.hex_6d.Def_Sendov_Analytic_Origin
set_option autoImplicit false
open Sendov
theorem solution (a : ℝ) : ∀ (q : Multiset ℂ),
    Continuous fun t : ℝ => (q.map (fun v => 1 - (a : ℂ) * (t : ℂ) * v)).prod := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
