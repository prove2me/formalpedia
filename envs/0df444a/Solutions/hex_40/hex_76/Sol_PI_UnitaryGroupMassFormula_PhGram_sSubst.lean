-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.sSubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:12:30.223464+00:00
-- url     : https://prove2.me/submissions/c4fe02ae-03d6-42ab-9503-e930ef8a6c9c

import Mathlib
import Definitions.hex_ed.hex_b4.Def_Formalism_PeriodIntegrals_FglGram
import Definitions.hex_a7.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsSubstitution
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Theorems.hex_75.hex_cf.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_PAdicPowerSeriesCoefficients_simeq_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Classical
namespace PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
section Calc
open PI.PhNormUnits.UnitaryGroupMassFormula.PAdicPowerSeriesCoefficients
private theorem simeq_iff_lemma {σ : Type*} (f g : MvPowerSeries σ ℂ_[p]) :
    Simeq f g ↔ PI.PhNormUnits.Simeq f g := Iff.rfl
end Calc
end PI.UnitaryGroupMassFormula.PhGram
end
end

set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
open PI.PhNormUnits.UnitaryGroupMassFormula.PAdicPowerSeriesCoefficients
namespace PI.UnitaryGroupMassFormula.PhGram
theorem _root_.solution {σ τ : Type*} [Finite τ] (s : τ → MvPowerSeries σ ℂ_[p]) (hs : ∀ i, Good (s i))
    {f g : MvPowerSeries τ ℂ_[p]} (h : Simeq f g) :
    Simeq (MvPowerSeries.subst s f) (MvPowerSeries.subst s g) := by
  exact (simeq_iff_lemma _ _).2
    (simeq_subst s (fun i => (hs i).1) (fun i => (hs i).2) ((simeq_iff_lemma _ _).1 h))
end PI.UnitaryGroupMassFormula.PhGram
