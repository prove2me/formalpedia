-- Prove2me | solution 1 for Formalism.ExponentWindows.G.graded_first_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:17:04.442834+00:00
-- url     : https://prove2.me/submissions/eced5ce5-592d-481e-8cf2-42cbf6af9704

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_52.hex_4c.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_iter
import Theorems.hex_3f.hex_4d.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_iter_of_le
import Theorems.hex_f0.hex_24.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_Ti_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : CoeffIterateGamma := by
  intro LL Ks Δ D _ _ _ _ _ Lev ℓ s E h1 hE f i
  rw [cf_iter, Ti_pow Lev (ℓ ^ E) (iter_of_le Lev.σ ℓ s E h1.1 hE) i]
  first
    | exact Module.algebraMap_end_apply _ _ _ _
    | rw [Module.algebraMap_end_apply]
    | simp [Algebra.algebraMap_eq_smul_one]
end Formalism.ExponentWindows.G
