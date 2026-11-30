-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.norm_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:06:12.577319+00:00
-- url     : https://prove2.me/submissions/27a418c3-2352-4e30-8596-bd5acef6e1e7

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
import Theorems.hex_07.hex_a8.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_sc_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
namespace PositivityTheory.Rg.Rsw.L.LWMaj
theorem _root_.solution (j : ℕ) (z : Z) : ‖sc j z‖ = ‖z‖ / 2 ^ j := by
  rw [sc_apply, norm_smul, norm_inv, norm_pow, Real.norm_two, div_eq_inv_mul]
end PositivityTheory.Rg.Rsw.L.LWMaj
