-- Prove2me | solution 1 for GlobalTheory.GaussMean.Step.volumeStep_of_siegelMean
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:25:30.278492+00:00
-- url     : https://prove2.me/submissions/200f3921-43bf-42f7-9f65-4d9df8ee21ff

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_89.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomainStatement
import Definitions.hex_f8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NegLogProdLValEtaLeAndPosStatement
import Definitions.hex_e0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianSumStabiliserUnfoldingStatement
import Definitions.hex_48.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqFundamentalDomainInterStatement
import Definitions.hex_fc.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuousStatement
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Definitions.hex_66.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitVectorOrthogonalInstanceRankThreeStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRatioRankFactorStatement
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EnnrealVolumeRatioStepCancel
import Theorems.hex_67.hex_ef.Thm_GlobalTheory_GaussMean_Step_ennreal_volume_ratio_step_cancel
import Theorems.hex_64.hex_b2.Thm_GlobalTheory_GaussMean_Step_meanConst_pos
import Theorems.hex_5c.hex_97.Thm_GlobalTheory_GaussMean_Step_rankFac_mul_meanConst
import Theorems.hex_2d.hex_33.Thm_GlobalTheory_GaussMean_Step_rankFac_pos
import Theorems.hex_52.hex_59.Thm_GlobalTheory_GaussMean_Step_volU_pos
import Theorems.hex_88.hex_e2.Thm_GlobalTheory_T_autInst_degree_rootDiscriminant_rank
import Theorems.hex_e9.hex_9c.Thm_GlobalTheory_T_automorphicInstance_exists_fundamental_domain
import Theorems.hex_9b.hex_3e.Thm_GlobalTheory_T_exists_unit_vector_orthogonal_instance_rank_three
import Theorems.hex_e6.hex_6c.Thm_GlobalTheory_T_gaussianQuadricDensity_exists_pos_continuous
import Theorems.hex_db.hex_b6.Thm_GlobalTheory_T_gaussianSum_stabiliserUnfolding
import Theorems.hex_58.hex_d5.Thm_GlobalTheory_T_leftQuotientCovolume_eq_fundamentalDomain_inter
import Theorems.hex_c3.hex_2c.Thm_GlobalTheory_T_mass_ratio_rank_factor
import Theorems.hex_9e.hex_9e.Thm_GlobalTheory_T_neg_log_prod_lValEta_le_and_pos
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Step
theorem solution : SiegelMean → VolumeStep := by
  intro hS I P Q hPQ hn s hs
  obtain ⟨I', e, x, A, xf, hperp, hsig⟩ := GlobalTheory.T.exists_unit_vector_orthogonal_instance_rank_three I P Q hPQ hn s hs
  refine ⟨I', e, x, A, hperp.1, hperp.2.1, hperp.2.2.1, hperp.2.2.2.1, hperp.2.2.2.2.1, hsig, ?_⟩
  intro c μf _ _ c' μf' _ _ hc hc'
  obtain ⟨fund, hfund⟩ := GlobalTheory.T.automorphicInstance_exists_fundamental_domain I μf
  have hU := GlobalTheory.T.gaussianSum_stabiliserUnfolding I I' e s x A xf hn hperp c μf c' μf' fund hc hc' hfund
  obtain ⟨-, hM⟩ := hS I hn s μf fund hfund
  have hcov := (GlobalTheory.T.leftQuotientCovolume_eq_fundamentalDomain_inter I μf fund Set.univ hfund MeasurableSet.univ
    (fun _ _ _ _ => Set.mem_univ _)).1
  rw [Set.univ_inter] at hcov
  have hf : Formalism.HermitianLatticesTheory.fDeg I.E = I.f := (GlobalTheory.T.autInst_degree_rootDiscriminant_rank I).1
  have hL : 0 < Formalism.HermitianLatticesTheory.lValEta I.E I.n := by
    have := (GlobalTheory.T.neg_log_prod_lValEta_le_and_pos I.E I.cm.cmUnram (I.n - 1) I.n (by omega)).2
    have hI : Finset.Ioc (I.n - 1) I.n = {I.n} := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rwa [hI, Finset.prod_singleton] at this
  have hd : 0 < ∏ v, gaussDens (I.ε v) (sgn ℝ s) := by
    refine Finset.prod_pos fun v _ => (GlobalTheory.T.gaussianQuadricDensity_exists_pos_continuous I.n (I.ε v)).2.2 s ?_
    obtain ⟨hp, hq⟩ := hPQ v
    cases s
    · have : 0 < I.qAt v := by
        have h1 : 1 ≤ Q := by simpa using hs
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.1 this
      exact ⟨a, (Finset.mem_filter.1 ha).2⟩
    · have : 0 < I.pAt v := by
        have h1 : 1 ≤ P := by simpa using hs
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.1 this
      exact ⟨a, (Finset.mem_filter.1 ha).2⟩
  have hR := GlobalTheory.T.mass_ratio_rank_factor I.E I.n (by omega)
  have hn' : I.n - 1 = I'.n := by have := hperp.2.1; omega
  rw [hf, hn'] at hR
  have hrm := rankFac_mul_meanConst I.E I.n hL
  rw [hf] at hrm
  refine ennreal_volume_ratio_step_cancel _ _ _ _ _ _ _ _ _ (meanConst_pos I.E I.n hL) hd (rankFac_pos I.E I.n hL)
    (pow_pos (volU_pos _) _) (pow_pos (volU_pos _) _) hrm hR ?_
  rw [← hU, hM, gaugeVol, hcov]
  simp only [div_eq_mul_inv]
  ring
