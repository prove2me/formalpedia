-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_subst_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:54:13.535143+00:00
-- url     : https://prove2.me/submissions/12a4bce9-11df-4196-8565-2b4f470cdb15

import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Theorems.hex_3d.hex_78.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_pair_hasSubst
import Theorems.hex_91.hex_c5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_subst_pair
import Theorems.hex_3b.hex_ea.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_cX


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
    (hv : MvPowerSeries.constantCoeff v = 0) (H : MvPowerSeries (Fin 2) (K0 p)) :
    MvPowerSeries.subst ![u, v] (swap2 H) = MvPowerSeries.subst ![v, u] H := by
  unfold swap2
  rw [sx_subst_pair (sx_pair_hasSubst hu hv) (sx_cX 1) (sx_cX 0), MvPowerSeries.subst_X (sx_pair_hasSubst hu hv),
    MvPowerSeries.subst_X (sx_pair_hasSubst hu hv)]
  rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
