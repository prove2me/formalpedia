-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.biaddSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:48:40.790774+00:00
-- url     : https://prove2.me/submissions/beaf5bb2-9606-4b08-958b-fb53575d4829

import Mathlib
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Theorems.hex_c2.hex_26.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_add
import Theorems.hex_f7.hex_50.Thm_P2M_PI_UnitaryGroupMassFormula_PhGram_subst_add__9765ee5b53ae
import Theorems.hex_c4.hex_71.Thm_PI_UnitaryGroupMassFormula_PhGram_subst_be
import Theorems.hex_c1.hex_ed.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_X
import Theorems.hex_a5.hex_6a.Thm_PI_UnitaryGroupMassFormula_PhGram_hasSubst_good
import Theorems.hex_40.hex_76.Thm_PI_UnitaryGroupMassFormula_PhGram_sSubst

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
section Exact
variable {σ τ : Type*}
variable {l ex ph : PowerSeries ℂ_[p]}
variable {s : τ → MvPowerSeries σ ℂ_[p]}
private theorem subst_add_gram_substitution_integral (hs : MvPowerSeries.HasSubst s) (f g : MvPowerSeries τ ℂ_[p]) :
    MvPowerSeries.subst s (f + g) = MvPowerSeries.subst s f + MvPowerSeries.subst s g := by
  rw [← MvPowerSeries.coe_substAlgHom hs, map_add]
end Exact
end PI.UnitaryGroupMassFormula.PhGram
end
end

set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]
namespace PI.UnitaryGroupMassFormula.PhGram
theorem _root_.solution : BiaddSub := by
  intro p _ l ex ph S H σ a b c ha hb hc
  have hsG : ∀ i, Good (![a, b, c] i) := by
    intro i
    fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc
  have hs := hasSubst_good hsG
  have h := sSubst ![a, b, c] hsG H.biadd
  have e0 : MvPowerSeries.subst ![a, b, c] (Xv 0 : MvPowerSeries (Fin 3) ℂ_[p]) = a :=
    MvPowerSeries.subst_X hs 0
  have e1 : MvPowerSeries.subst ![a, b, c] (Xv 1 : MvPowerSeries (Fin 3) ℂ_[p]) = b :=
    MvPowerSeries.subst_X hs 1
  have e2 : MvPowerSeries.subst ![a, b, c] (Xv 2 : MvPowerSeries (Fin 3) ℂ_[p]) = c :=
    MvPowerSeries.subst_X hs 2
  rw [subst_be H.data hs (cc_add H.data (cc_X 0) (cc_X 1)) (cc_X 2),
    subst_add' H.data hs (cc_X 0) (cc_X 1), subst_add_gram_substitution_integral hs,
    subst_be H.data hs (cc_X 0) (cc_X 2), subst_be H.data hs (cc_X 1) (cc_X 2), e0, e1, e2] at h
  exact h
end PI.UnitaryGroupMassFormula.PhGram
