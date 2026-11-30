-- Prove2me | solution 1 for Formalism.MainNotions.J.expMv_eq_Ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:11:43.924964+00:00
-- url     : https://prove2.me/submissions/4b331fdf-c653-4519-abb5-4e61b5b60229

import Definitions.hex_dd.hex_53.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSo
import Definitions.hex_a2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_KerTies
import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
import Theorems.hex_bc.hex_70.Thm_Formalism_MainNotions_J_coeff_Ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric
variable (p : ℕ) [Fact p.Prime]
namespace Formalism.MainNotions.J
theorem _root_.solution {ι : Type} {f : MvPowerSeries ι ℂ_[p]} (hf : constantCoeff f = 0) : expMv f = Ex f := by
  ext n
  rw [coeff_Ex hf]
  show ∑ k ∈ Finset.range ((n.sum fun _ k => k) + 1),
      MvPowerSeries.coeff n (f ^ k) / (k.factorial : ℂ_[p]) = _
  refine Finset.sum_congr (by rfl) fun k _ => ?_
  exact div_eq_inv_mul (MvPowerSeries.coeff n (f ^ k)) (k.factorial : ℂ_[p])
end Formalism.MainNotions.J
