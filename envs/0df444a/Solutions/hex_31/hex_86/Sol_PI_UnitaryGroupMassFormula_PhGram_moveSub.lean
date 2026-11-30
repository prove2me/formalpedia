-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.moveSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:06:50.916135+00:00
-- url     : https://prove2.me/submissions/2fc96503-9199-4883-94ad-da084b0e71c4

import Mathlib
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Theorems.hex_b1.hex_bf.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_mulBy
import Theorems.hex_b3.hex_1a.Thm_PI_UnitaryGroupMassFormula_PhGram_mulBy_mulBy
import Theorems.hex_b9.hex_29.Thm_PI_UnitaryGroupMassFormula_PhGram_subst_mulBy
import Theorems.hex_c4.hex_71.Thm_PI_UnitaryGroupMassFormula_PhGram_subst_be
import Theorems.hex_c1.hex_ed.Thm_PI_UnitaryGroupMassFormula_PhGram_cc_X
import Theorems.hex_a5.hex_6a.Thm_PI_UnitaryGroupMassFormula_PhGram_hasSubst_good
import Theorems.hex_0f.hex_2c.Thm_PI_UnitaryGroupMassFormula_PhGram_goodMul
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
end Exact
private theorem be_comm' {σ : Type*} {l ex ph : PowerSeries ℂ_[p]} (x y : MvPowerSeries σ ℂ_[p]) :
    be l ex ph x y = be l ex ph y x := by
  have hxy : add l ex x y = add l ex y x := by
    show pt ex (lg l x + lg l y) = pt ex (lg l y + lg l x)
    rw [add_comm]
  show phAt ph (add l ex x y) - phAt ph x - phAt ph y = phAt ph (add l ex y x) - phAt ph y - phAt ph x
  rw [hxy, sub_right_comm]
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
theorem _root_.solution : MoveSub := by
  intro p _ l ex ph S H σ α α' hα hα' a b ha hb
  have hu : Good (mulBy l ex α.1 a) := goodMul p l ex ph S H σ α hα a ha
  have hsG : ∀ i, Good (![b, mulBy l ex α.1 a] i) := by
    intro i
    fin_cases i
    · simpa using hb
    · simpa using hu
  have hs := hasSubst_good hsG
  have h := sSubst ![b, mulBy l ex α.1 a] hsG (H.conj α' hα')
  have e0 : MvPowerSeries.subst ![b, mulBy l ex α.1 a] (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]) = b :=
    MvPowerSeries.subst_X hs 0
  have e1 : MvPowerSeries.subst ![b, mulBy l ex α.1 a] (Xv 1 : MvPowerSeries (Fin 2) ℂ_[p]) =
      mulBy l ex α.1 a :=
    MvPowerSeries.subst_X hs 1
  rw [subst_be H.data hs (cc_mulBy H.data α'.1 (cc_X 0)) (cc_X 1), subst_mulBy H.data hs α'.1 (cc_X 0),
    subst_be H.data hs (cc_X 0) (cc_mulBy H.data α'.2 (cc_X 1)), subst_mulBy H.data hs α'.2 (cc_X 1),
    e0, e1, mulBy_mulBy H.data α.1 α'.2 ha.1] at h
  rw [be_comm' (mulBy l ex α.1 a), be_comm' (mulBy l ex (α'.2 * α.1) a)]
  exact h
end PI.UnitaryGroupMassFormula.PhGram
