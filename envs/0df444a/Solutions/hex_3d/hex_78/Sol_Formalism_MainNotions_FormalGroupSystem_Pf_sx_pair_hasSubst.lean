-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_pair_hasSubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:25:32.841688+00:00
-- url     : https://prove2.me/submissions/bf301925-9392-4b71-9d0e-cd505328d594

import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Theorems.hex_7b.hex_c0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp UnrOK)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {τ : Type} {u v : MvPowerSeries τ (K0 p)} (hu : MvPowerSeries.constantCoeff u = 0)
    (hv : MvPowerSeries.constantCoeff v = 0) : MvPowerSeries.HasSubst ![u, v] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (sx_two (τ := τ) hu hv)
end Formalism.MainNotions.FormalGroupSystem.Pf
