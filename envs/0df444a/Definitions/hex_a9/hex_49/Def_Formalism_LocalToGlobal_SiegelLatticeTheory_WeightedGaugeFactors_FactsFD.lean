-- Prove2me | Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsFD
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsFD
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:00:01.887131+00:00
-- url     : https://prove2.me/theorems/a949b4f9-582b-5307-ada5-1cd8a53f40c0
-- title:
--   Facts FD
-- statement:
--   Definitions and structural lemmas for Facts FD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/WeightedGaugeFactors/FactsFD.lean

import Definitions.hex_00.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFD
import Definitions.hex_be.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_FdegUniqG
import Definitions.hex_d3.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_ExistsG
import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_cc.hex_e0.Thm_Formalism_L2_SG_Pf_SzHypFD_dsig_eq
import Theorems.hex_4f.hex_23.Thm_Formalism_MainNotions_BesselDiscreteSeries_discrete_series_exists_of_fact
import Theorems.hex_d9.hex_0b.Thm_Formalism_MainNotions_BridgeLemma_szh_gap
import Theorems.hex_44.hex_98.Thm_Formalism_MainNotions_BridgeLemma_szh_hc
import Theorems.hex_2e.hex_ef.Thm_Formalism_MainNotions_GapDS_thrE_le
import Theorems.hex_4b.hex_56.Thm_Formalism_MainNotions_S_Pv_DegI_minpq_pos
import Theorems.hex_ea.hex_b6.Thm_Formalism_MainNotions_nS_cast
import Theorems.hex_fd.hex_4a.Thm_Formalism_MainNotions_six_le_n
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_17.hex_21.Thm_P2M_Formalism_BasicNotions_Examples__CD_sign_split_equiv_inl_4ae9369d95e2
import Theorems.hex_82.hex_78.Thm_P2M_Formalism_BasicNotions_Examples__CD_sign_split_equiv_inr_b8e1d836d329
import Theorems.hex_2a.hex_e5.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_fdegOf_of_isFdeg__7e1323883fb0
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_92.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_key
import Theorems.hex_73.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_psiFor
import Theorems.hex_c2.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_exists_isMu
import Theorems.hex_f3.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularPsiTransport_key
import Theorems.hex_ea.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_fdCons_cd
import Theorems.hex_b9.hex_cf.Thm_ReciprocityTheory_ChartRestriction_DS_fdcGood_of_isDS
import Theorems.hex_6f.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_muCD_eq_cd_vol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.L2.SG.OwnFacts.FD
variable {D : D7}
theorem cdScale_eq_muCD (hT : Ties D) :
    ((D.s.cdScale _ (epsSH D.R) : ENNReal) • Formalism.REAL.muG (epsSH D.R)) = ReciprocityTheory.ChartRestriction.DS.muCD (epsSH D.R) := by
  ext A hA
  rw [hT.cdScale_tie _ (epsSH D.R) _ _ (Formalism.BasicNotions.Examples₂.CD.e0 (epsSH D.R)) (Formalism.BasicNotions.Examples₂.CD.sign_split_equiv_inl (epsSH D.R))
    (Formalism.BasicNotions.Examples₂.CD.sign_split_equiv_inr (epsSH D.R)) A hA]
  rw [ReciprocityTheory.ChartRestriction.DS.muCD_eq_cd_vol D.cd (Formalism.BasicNotions.Examples₂.CD.e0 (epsSH D.R)) (Formalism.BasicNotions.Examples₂.CD.sign_split_equiv_inl (epsSH D.R))
    (Formalism.BasicNotions.Examples₂.CD.sign_split_equiv_inr (epsSH D.R)) A hA]
theorem thr_lt {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT : ℝ} (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (hCL : 1 ≤ Cl * large₂.sc.L) :
    ReciprocityTheory.ChartRestriction.DS.thrStar (epsSH D.R) + 1 < Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * large₂.sc.L := by
  have e : ReciprocityTheory.ChartRestriction.DS.thrStar (epsSH D.R) = Formalism.MainNotions.GapDS.thrE (epsSH D.R) := by
    unfold ReciprocityTheory.ChartRestriction.DS.thrStar Formalism.MainNotions.GapDS.thrE Formalism.MainNotions.GapDS.thrDS ReciprocityTheory.ChartRestriction.DS.S7.q0
    rfl
  rw [e]
  have hn := Formalism.MainNotions.nS_cast D
  have h6 := Formalism.MainNotions.six_le_n D
  rw [← hn] at h6 ⊢
  set n : ℝ := ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) with hnd
  have e2 : Formalism.MainNotions.GapDS.thrE (epsSH D.R) ≤ 4 * n ^ 3 := Formalism.MainNotions.GapDS.thrE_le (epsSH D.R) (by linarith)
  have hf : (1 : ℝ) ≤ (D.R.f : ℝ) := by
    have hmf : D.R.m ^ 4 ≤ D.R.f := by unfold StandingHypotheses at hH; exact hH.2.2.1
    have h2 := D.R.two_le_m
    have : 1 ≤ D.R.m ^ 4 := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast le_trans this hmf
  have hf5 : (1 : ℝ) ≤ (D.R.f : ℝ) ^ 5 := one_le_pow₀ hf
  have hn19 : 4 * n ^ 3 + 1 < n ^ 19 := by
    have e3 : n ^ 19 = n ^ 3 * n ^ 16 := by ring
    have e4 : (5 : ℝ) < n ^ 16 := by
      have : (6 : ℝ) ^ 16 ≤ n ^ 16 := pow_le_pow_left₀ (by norm_num) h6 16
      nlinarith
    have e5 : 1 ≤ n ^ 3 := one_le_pow₀ (by linarith)
    rw [e3]; nlinarith
  have e6 : n ^ 19 ≤ n ^ 19 * (D.R.f : ℝ) ^ 5 := le_mul_of_one_le_right (by positivity) hf5
  have e7 : n ^ 19 * (D.R.f : ℝ) ^ 5 ≤ (Cl * large₂.sc.L) * (n ^ 19 * (D.R.f : ℝ) ^ 5) :=
    le_mul_of_one_le_left (by positivity) hCL
  have e8 : Cl * n ^ 19 * (D.R.f : ℝ) ^ 5 * large₂.sc.L = (Cl * large₂.sc.L) * (n ^ 19 * (D.R.f : ℝ) ^ 5) := by ring
  rw [e8]; linarith
theorem dsig_eq {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT : ℝ} (hT : Ties D) (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (hCL : 1 ≤ Cl * large₂.sc.L) (τ : D.what₂.Tau) :
    D.dsig τ = ReciprocityTheory.ChartRestriction.DS.dimVlam (lamSH D.R (D.hc τ)) := by
  have hg := Formalism.MainNotions.BridgeLemma.szh_gap hH τ
  have hth := thr_lt hH hCL
  have hlam := Formalism.MainNotions.BridgeLemma.szh_hc hH τ
  have hpq := Formalism.MainNotions.S.Pv.DegI.minpq_pos D
  have hp : 1 ≤ ReciprocityTheory.ChartRestriction.DS.pOf (epsSH D.R) := le_trans hpq (min_le_left _ _)
  have hq : 1 ≤ ReciprocityTheory.ChartRestriction.DS.qOf (epsSH D.R) := le_trans hpq (min_le_right _ _)
  have hthE : Formalism.MainNotions.GapDS.thrE (epsSH D.R) < Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * large₂.sc.L := by
    have e : ReciprocityTheory.ChartRestriction.DS.thrStar (epsSH D.R) = Formalism.MainNotions.GapDS.thrE (epsSH D.R) := by
      unfold ReciprocityTheory.ChartRestriction.DS.thrStar Formalism.MainNotions.GapDS.thrE Formalism.MainNotions.GapDS.thrDS ReciprocityTheory.ChartRestriction.DS.S7.q0
      rfl
    linarith
  obtain ⟨H, i1, i2, σ, hσ⟩ := Formalism.MainNotions.BesselDiscreteSeries.discrete_series_exists_of_fact _ (epsSH D.R) _ hlam _ hg hthE
  have : CompleteSpace H := hσ.1
  have : Nontrivial H := hσ.2.1
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨d, hd⟩ := ReciprocityTheory.ChartRestriction.DS.fdcGood_of_isDS hσ
  have hd' : IsFdeg ((D.s.cdScale _ (epsSH D.R) : ENNReal) • Formalism.REAL.muG (epsSH D.R)) σ d := by
    rw [cdScale_eq_muCD hT]; exact hd
  have hdd : d = D.dsig τ := hT.dsig_tie τ H σ d hσ hd'
  set h : ℝ := Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * large₂.sc.L with hhdef
  have hq0 : 1 ≤ ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH D.R) := le_min hp hq
  have h8 : 8 * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) * ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH D.R) < h := by
    have h1 := le_max_right
      (((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) * (ReciprocityTheory.ChartRestriction.DS.pOf (epsSH D.R) : ℝ) *
        (ReciprocityTheory.ChartRestriction.DS.qOf (epsSH D.R) : ℝ) + 1)
      (16 * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) * (ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH D.R) : ℝ) +
        8 * Real.sqrt (2 * (ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH D.R) : ℝ)))
    have h2 : 0 ≤ 8 * Real.sqrt (2 * (ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH D.R) : ℝ)) := by positivity
    have h3 : 0 ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) * (ReciprocityTheory.ChartRestriction.DS.S7.q0 (epsSH D.R) : ℝ) := by positivity
    have hh := hth
    unfold ReciprocityTheory.ChartRestriction.DS.thrStar at hh
    linarith
  have hΨ : ∀ μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ, ReciprocityTheory.ChartRestriction.DS.S7.IsHCParam μ →
      ReciprocityTheory.ChartRestriction.DS.GapAtLeast (epsSH D.R) μ h →
      ∃ (T : ReciprocityTheory.ChartRestriction.DS.S7.KType (epsSH D.R) (ReciprocityTheory.ChartRestriction.DS.lowK (epsSH D.R) μ))
        (Ψ : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ → (T.V →L[ℂ] T.V)),
        ReciprocityTheory.ChartRestriction.DS.IsPsiFor (epsSH D.R) μ T Ψ := by
    intro μ hμ hgμ
    obtain ⟨T⟩ := ReciprocityTheory.ChartRestriction.DS.HW.kType_exists (epsSH D.R) μ hμ
    obtain ⟨m, hm⟩ := ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_isMu hμ
    exact ⟨T, _, (ReciprocityTheory.ChartRestriction.DS.Lap.Base.psiFor _ _ μ h T m hμ hm hgμ hq0 h8).1⟩
  have key := ReciprocityTheory.ChartRestriction.DS.fdCons_cd hp hq hlam hg hth hΨ hσ hv
  rw [ReciprocityTheory.ChartRestriction.DS.fdegOf_of_isFdeg' hd hv] at key
  rw [← hdd, key]
instance factDsigHC : Fact Formalism.L2.SG.Pf.SzHypFD.DsigHC :=
  ⟨fun _ _ _ _ _ _ _ _ _ hT hH hCL τ => dsig_eq hT hH hCL τ⟩
end Formalism.L2.SG.OwnFacts.FD


