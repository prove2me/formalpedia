-- Prove2me | solution 1 for O3.stage9Delta_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:02.533178+00:00
-- url     : https://prove2.me/submissions/f59d71de-9696-481c-85e3-fa78fdde327e

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_90.hex_36.Thm_O3_stage9Kappa_mono_succ

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n i : ℕ} (hin : i < n) :
    0 ≤ stage9Delta n i := by
  unfold stage9Delta
  exact sub_nonneg.mpr (stage9Kappa_mono_succ hin)
end O3
