-- Prove2me | solution 1 for O3.stage9Kappa_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:57:56.078421+00:00
-- url     : https://prove2.me/submissions/3f3f0d1d-c31d-4a17-964b-a03e2894733f

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_90.hex_36.Thm_O3_stage9Kappa_mono_succ

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    stage9Kappa n i ≤ stage9Kappa n j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
      exact (ih (by omega)).trans (stage9Kappa_mono_succ (by omega))
end O3
