-- Prove2me | solution 3 for Sendov.continuous_prodC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:42:51.620842+00:00
-- url     : https://prove2.me/submissions/5f3aced8-3d58-414f-8705-712180330d83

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold prod; first | fun_prop | continuity | measurability | simp_all | aesop)
