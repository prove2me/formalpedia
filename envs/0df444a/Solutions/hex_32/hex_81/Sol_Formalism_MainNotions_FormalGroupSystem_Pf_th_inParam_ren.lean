-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_inParam_ren
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:31:49.027757+00:00
-- url     : https://prove2.me/submissions/fa6c06ea-95e4-45c9-bab0-c00e2fa75b89

import Definitions.hex_c6.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpRename
import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
import Theorems.hex_da.hex_73.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_hasSubst_lX
import Theorems.hex_8d.hex_ba.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_hasSubst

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
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {κ σ : Type} [Finite κ] [Finite σ] (φ : κ → σ) (f : MvPowerSeries κ (K0 p)) :
    inParam p (ren φ f) = ren φ (inParam p f) := by
  unfold inParam ren
  rw [MvPowerSeries.subst_comp_subst_apply (th_ren_hasSubst φ) (th_hasSubst_lX p),
    MvPowerSeries.subst_comp_subst_apply (th_hasSubst_lX p) (th_ren_hasSubst φ)]
  congr 1
  funext k
  rw [MvPowerSeries.subst_X (th_hasSubst_lX p)]
  have hX : PowerSeries.HasSubst (MvPowerSeries.X k : MvPowerSeries κ (K0 p)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_X k)
  have e3 : MvPowerSeries.subst (fun k => (MvPowerSeries.X (φ k) : MvPowerSeries σ (K0 p)))
      (PowerSeries.subst (MvPowerSeries.X k : MvPowerSeries κ (K0 p)) (logF p)) =
      PowerSeries.subst (MvPowerSeries.subst (fun k => (MvPowerSeries.X (φ k) : MvPowerSeries σ (K0 p)))
        (MvPowerSeries.X k : MvPowerSeries κ (K0 p))) (logF p) :=
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.hasSubst_iff.1 hX) (th_ren_hasSubst φ) _
  rw [e3, MvPowerSeries.subst_X (th_ren_hasSubst φ)]
end Formalism.MainNotions.FormalGroupSystem.Pf
