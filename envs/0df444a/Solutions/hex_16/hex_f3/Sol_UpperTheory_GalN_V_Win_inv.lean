-- Prove2me | solution 1 for UpperTheory.GalN.V.Win.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:36:43.464763+00:00
-- url     : https://prove2.me/submissions/a2e96046-d3f6-4dbe-af92-f5b41156d368

import Mathlib
import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
import Theorems.hex_88.hex_3a.Thm_UpperTheory_GalN_V_WinC_map_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
namespace UpperTheory.GalN.V
namespace Win
theorem _root_.solution {q : ℕ} (hq : 0 < q) {wt : ℝ} {B : Multiset ℂ} (h : Win q (-wt) B) : Win q wt (B.map (·⁻¹)) := by
  unfold Win at *
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e : ((q : ℝ) ^ (-wt / 2))⁻¹ = (q : ℝ) ^ (wt / 2) := by
    rw [neg_div, Real.rpow_neg hq'.le, inv_inv]
  rw [← e]
  exact h.map_inv (Real.rpow_pos_of_pos hq' _) (Real.sqrt_pos.mpr hq')
end Win
end UpperTheory.GalN.V
