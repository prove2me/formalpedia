-- Prove2me | solution 1 for PI.BeDiagZp.intSubst_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:45:30.060125+00:00
-- url     : https://prove2.me/submissions/41ad8cf5-4760-4688-8306-3a30e3973167

import Definitions.hex_61.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_SubstOps
import Definitions.hex_3f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_PowerSeriesDiagonalLinear
import Theorems.hex_3a.hex_01.Thm_PI_BeDiagZp_SubstW_mvsubst_mem_SerS
import Theorems.hex_69.hex_6d.Thm_PI_BeDiagZp_SubstW_integral_iff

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
open PI PI.BeDiagZp
open SubstW
namespace PI.BeDiagZp
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (σ τ : Type) [Finite σ] (f : MvPowerSeries σ ℂ_[p])
    (s : σ → MvPowerSeries τ ℂ_[p]), (∀ i, MvPowerSeries.constantCoeff (s i) = 0) →
    (∀ i, IntegralMv (s i)) → IntegralMv f → IntegralMv (MvPowerSeries.subst s f) := by
  intro p _ σ τ _ f s h0 hs hf
  rw [integral_iff] at hf ⊢
  exact mvsubst_mem_SerS (Rint p) h0 (fun i => (integral_iff (s i)).1 (hs i)) hf
end PI.BeDiagZp
