-- Prove2me | solution 1 for JwsCrit.empty_crit_not_wellFormed
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:39:33.224703+00:00
-- url     : https://prove2.me/submissions/321108e2-b0be-4d63-81fc-1d860bb9e13d

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

theorem aux_main_empty_crit_not_wellFormed (h : Header) (hc : "crit" ∈ h.names)
    (hempty : h.critValue = []) : ¬ wellFormed h := by
  intro hwf
  exact (hwf.2 hc).1 hempty

end JwsCrit

open JwsCrit

theorem solution (h : Header) (hc : "crit" ∈ h.names)
    (hempty : h.critValue = []) : ¬ wellFormed h :=
  JwsCrit.aux_main_empty_crit_not_wellFormed h hc hempty
