-- Prove2me | solution 1 for Sendov.continuous_Fprod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T19:04:10.257024+00:00
-- url     : https://prove2.me/submissions/4ec2ebce-d5dc-4a43-876d-c5bb136e1f39

import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_91.hex_96.Def_Sendov_Analytic_Maclaurin
import Definitions.hex_e6.hex_02.Def_Sendov_Analytic_Defect
import Definitions.hex_58.hex_af.Def_Sendov_Common_Quadratic
import Definitions.hex_33.hex_80.Def_Sendov_Analytic_Polar
import Definitions.hex_de.hex_6d.Def_Sendov_Analytic_Origin
import Theorems.hex_01.hex_65.Thm_Sendov_continuous_prodC

set_option autoImplicit false
open Sendov
namespace Sendov
theorem _root_.solution (a : ℝ) (q : Multiset ℂ) : Continuous (Fprod a q) :=
  continuous_prodC a q
end Sendov
