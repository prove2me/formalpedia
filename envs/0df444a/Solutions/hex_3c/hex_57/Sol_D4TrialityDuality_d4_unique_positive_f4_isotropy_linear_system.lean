-- Prove2me | solution 1 for D4TrialityDuality.d4_unique_positive_f4_isotropy_linear_system
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:13:45.804033+00:00
-- url     : https://prove2.me/submissions/3d261dd9-3169-457e-8aa4-6e6d7fc8fbfe

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution (wf wc : Int) :
    ((9 + 3 * wc = 2 * (3 + 2 * wf + wc) ∧
      6 * wc - 2 * (3 + 2 * wf + wc) = -6 * wc) ↔
     (wf = 1 ∧ wc = 1)) := by
  constructor
  · intro ⟨h1, h2⟩
    omega
  · intro ⟨hwf, hwc⟩
    omega
