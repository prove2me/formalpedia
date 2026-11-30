-- Prove2me | solution 1 for MeasureTheory.stoppedProcess_indicator_stoppedProcess_indicator_of_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:15:01.377425+00:00
-- url     : https://prove2.me/submissions/e98a2702-9211-44ff-b1d6-eac47453e007

import Theorems.hex_92.hex_7c.Thm_Filter_EventuallyEq_indist
import Theorems.hex_6f.hex_cc.Thm_IsCadlag_comp_of_monotone_of_continuous
import Theorems.hex_bd.hex_b7.Thm_IsCadlag_finite_largeLeftJumpSet
import Theorems.hex_18.hex_a4.Thm_IsCadlag_leftJumpSet_eq_discontinuitySet
import Theorems.hex_35.hex_7c.Thm_IsCadlag_norm
import Theorems.hex_cd.hex_c6.Thm_IsCadlag_norm_sq
import Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
import Theorems.hex_f5.hex_81.Thm_IsRightContinuous_comp_of_monotone_of_continuous
import Theorems.hex_67.hex_2b.Thm_MeasureTheory_stoppedProcess_indicator_sub
import Theorems.hex_a9.hex_cb.Thm_ProbabilityTheory_Indistinguishable_ae_eq
import Theorems.hex_99.hex_f3.Thm_ProbabilityTheory_Indistinguishable_ae_eq_eval
import Theorems.hex_f9.hex_c0.Thm_ProbabilityTheory_Indistinguishable_fun_comp
import Theorems.hex_98.hex_38.Thm_ProbabilityTheory_Indistinguishable_fun_comp_u2082__p2m_74d3b7823b12
import Theorems.hex_05.hex_12.Thm_ProbabilityTheory_Indistinguishable_prodMk
import Theorems.hex_54.hex_fe.Thm_ProbabilityTheory_Indistinguishable_refl
import Theorems.hex_28.hex_60.Thm_ProbabilityTheory_Indistinguishable_rfl
import Theorems.hex_fe.hex_08.Thm_ProbabilityTheory_Indistinguishable_symm
import Theorems.hex_12.hex_84.Thm_ProbabilityTheory_Indistinguishable_trans
import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Stopping



open MeasureTheory Filter
open scoped ENNReal Topology

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Nonempty ι]
  {τ : Ω → WithTop ι} {ω : Ω} {t : ι} {X Y : ι → Ω → E}



variable [LinearOrder ι]


theorem solution [OrderBot ι] [Zero E]
    {σ : Ω → WithTop ι} (h : σ ≤ τ) :
    stoppedProcess (fun i ↦ {ω | ⊥ < σ ω}.indicator
        (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ i)) σ
      = stoppedProcess (fun i ↦ {ω | ⊥ < σ ω}.indicator (X i)) σ := by
  simp_rw [stoppedProcess_indicator_comm', stoppedProcess_stoppedProcess_of_le_right h]
  ext t ω
  by_cases hω : ⊥ < σ ω
  · have hω' : ⊥ < τ ω := hω.trans_le (h ω)
    simp [hω, hω']
  · simp [hω]
