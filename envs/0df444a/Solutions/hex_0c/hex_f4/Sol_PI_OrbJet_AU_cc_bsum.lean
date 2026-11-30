-- Prove2me | solution 1 for PI.OrbJet.AU.cc_bsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:17:53.109458+00:00
-- url     : https://prove2.me/submissions/2dc934dc-025b-40bc-a635-123a80fa4167

import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
import Theorems.hex_2f.hex_5a.Thm_PI_OrbJet_AU_hasSubst_Xs
import Theorems.hex_32.hex_05.Thm_PI_OrbShared_Tri_IsTri_constantCoeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared
variable (D : D7) (p : ℕ) [Fact p.Prime]
namespace PI.OrbJet.AU
theorem _root_.solution {N0 N1 : ℕ} (sg : ℂ_[p]) (be : MvPowerSeries (ZMod (nP D p)) ℂ_[p]) (hbe : constantCoeff be = 0) :
    constantCoeff (sg • bsum D p (N0 := N0) (N1 := N1) be) = 0 := by
  unfold bsum
  rw [MvPowerSeries.smul_eq_C_mul, map_mul, map_sum]
  rw [Finset.sum_eq_zero (fun a _ => ?_), mul_zero]
  rw [map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  exact MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_Xs D p a b)
    (fun s => MvPowerSeries.constantCoeff_X _) hbe
end PI.OrbJet.AU
