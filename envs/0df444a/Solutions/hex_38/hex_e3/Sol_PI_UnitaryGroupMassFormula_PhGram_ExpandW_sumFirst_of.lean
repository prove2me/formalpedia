-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.ExpandW.sumFirst_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:47:03.514911+00:00
-- url     : https://prove2.me/submissions/ad2988e0-b3b5-410d-812e-18301f782585

import Mathlib
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
import Definitions.hex_7e.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_OrthogonalSplitPolarizationVanishes
import Definitions.hex_31.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_Expand
import Theorems.hex_a4.hex_33.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_be_zero_left
import Theorems.hex_ea.hex_50.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_mulBy_zero
import Theorems.hex_6f.hex_29.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_mulBy_add
import Theorems.hex_fa.hex_d1.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_good_mulBy_sum
import Theorems.hex_bc.hex_cd.Thm_PI_UnitaryGroupMassFormula_PhGram_sAdd
import Theorems.hex_06.hex_b2.Thm_PI_UnitaryGroupMassFormula_PhGram_sRefl
import Theorems.hex_3c.hex_64.Thm_PI_UnitaryGroupMassFormula_PhGram_sSymm
import Theorems.hex_dd.hex_e7.Thm_PI_UnitaryGroupMassFormula_PhGram_sTrans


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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram PI.UnitaryGroupMassFormula.PhGram.ExpandW
open PI.FglGram PI.UnitaryGroupMassFormula.PhGram
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]} {σ : Type}
namespace PI.UnitaryGroupMassFormula.PhGram.ExpandW
theorem _root_.solution (hGA : GoodAdd) (hBS : BiaddSub) : SumFirst := by
  intro p _ l ex ph S H σ ι s e a b ha hb he
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [mulBy_zero H.data, be_zero_left H.data hb.1]
    exact sRefl 0
  | insert i s hi ih =>
    have he' : ∀ j ∈ s, Good (mulBy l ex (e j) a) := fun j hj => he j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mulBy_add H.data ha.1]
    have hY := good_mulBy_sum hGA H ha s e he'
    exact sTrans (sAdd (sRefl _) (ih he'))
      (sSymm (hBS p l ex ph S H σ _ _ b (he i (Finset.mem_insert_self i s)) hY hb))
end PI.UnitaryGroupMassFormula.PhGram.ExpandW
