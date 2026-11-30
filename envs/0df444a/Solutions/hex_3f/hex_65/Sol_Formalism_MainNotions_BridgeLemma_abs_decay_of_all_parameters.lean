-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.abs_decay_of_all_parameters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:36.397059+00:00
-- url     : https://prove2.me/submissions/cb66140d-3d36-48d5-a604-b619217edfbe

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_8f.hex_8a.Thm_Formalism_MainNotions_BridgeLemma_rank_eq_two_mul_add_two
import Theorems.hex_b8.hex_3e.Thm_Formalism_MainNotions_BridgeLemma_rpow_neg_half_eq_sqrt_inv
import Theorems.hex_6c.hex_78.Thm_Formalism_MainNotions_BridgeLemma_formal_degree_pos
import Theorems.hex_cd.hex_f5.Thm_Formalism_MainNotions_BridgeLemma_degree_ratio_iteration_alt
import Theorems.hex_d5.hex_8e.Thm_Formalism_MainNotions_BridgeLemma_threshold_bound_size_decay
import Theorems.hex_e7.hex_8a.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_sectionExists
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
import Theorems.hex_92.hex_83.Thm_Formalism_MainNotions_BridgeLemma_one_le_lossP
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 A Cn C1 CDl hilbertNinetyConstant Cpr Ca Ch : ℝ)
    (hCn : 0 ≤ Cn) (hCpr : Cpr ≤ Cn) (hCa : 0 ≤ Ca) (hilbertNinetyConstant_pos : 0 ≤ hilbertNinetyConstant) (hCh0 : 0 ≤ Ch) (hCh : CDl + 1 ≤ Ch)
    (hn : (D.R.r : ℝ) ^ (hilbertNinetyConstant * (D.R.m : ℝ)) ≤ large₂.sc.b ^ (2 * (D.R.m : ℝ) ^ 2))
    (hA2 : VanishingOnXAndXPlusBranching.adm2 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CDl)
    (hA9 : VanishingOnXAndXPlusBranching.adm9 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1)
    (hDeg : DegreeRatioUnitShiftBound D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 hilbertNinetyConstant)
    (hAbs : AbsAllParameters D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cn Ca) :
    AbsWithSizeDecay D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cpr Ca Ch := by
  intro τ w w' hTT θ hθ W hGW S hGS hdeg γ p hRel θ' hθ' νR hν hHyp q hq hDr
  have hH0 := hHyp.1
  have hb := one_le_b large₂
  have hb0 : 0 < large₂.sc.b := lt_of_lt_of_le one_pos hb
  have hGW2 := hGW
  obtain ⟨_, _, hz, hz', hTz, hTz', _⟩ := hGW2
  have hT : 0 < Tr D w := by
    unfold Tr; exact_mod_cast hTT.1.pos
  have hT' : 0 < Tr D w' := by
    unfold Tr; exact_mod_cast hTT.2.1.pos
  have hk1 : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  obtain ⟨μsec, hμ⟩ := Formalism.FourierDecayAlt.P.SettingConstruction.sectionExists D.R.k D.R.rS W.z W.z' hk1 hz hz' (by rw [hTz]; exact hT)
    (by rw [hTz']; exact hT')
  obtain ⟨K, hK0, hKe⟩ := hA9 hH0 τ w w' hTT θ hθ W hGW μsec hμ
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv, -⟩ := hH0.1
  have hv0 : 0 < D.host.v := lt_of_lt_of_le one_pos hv
  have hl00 : l1dist (lamD D τ) (lamD D τ) = 0 := by
    unfold l1dist; simp
  have hR0 : 0 ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 := by positivity
  set M := lossP large₂.sc.b Ca D.R.m W.z W.z' γ p *
      (Ca / (D.R.k * D.host.v)) ^ (D.R.rS * (D.R.k - 2 - D.R.rS)) *
      (‖DminN W.z W.z' γ D.R.rS‖ ^ (D.R.k - 2 - D.R.rS))⁻¹ with hMd
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ lossP large₂.sc.b Ca D.R.m W.z W.z' γ p :=
      le_trans zero_le_one (one_le_lossP large₂.sc.b D.R.m W.z W.z' γ p hb hCa)
    have h2 : 0 ≤ Ca / (D.R.k * D.host.v) := div_nonneg hCa (mul_nonneg hk0 hv0.le)
    positivity
  have hJ : ∀ (lam'' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A' : LocS W),
      l1dist lam'' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 → GoodS D lam'' A' → ‖A'.J νR γ‖ ≤ M :=
    fun lam'' A' hr hA' => hAbs τ w w' hTT θ hθ W hGW lam'' hr A' hA' γ p hRel θ' hθ' νR hν hHyp hDr

  have hjh : ∀ (lam'' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A' : LocS W),
      l1dist lam'' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 → GoodS D lam'' A' →
      ‖jhUnit D w w' A' μsec νR γ‖ = Real.sqrt (A'.deg / K) * ‖A'.J νR γ‖ := by
    intro lam'' A' hr hA'
    have hd := formal_degree_pos D hA'
    have hpos : 0 < K / A'.deg := div_pos hK0 hd
    unfold jhUnit
    rw [hKe lam'' hr A' hA', ENNReal.toReal_ofReal hpos.le, rpow_neg_half_eq_sqrt_inv hpos, inv_div, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hr1 : (1 : ℝ) ≤ D.R.r := by
    have h2 := D.R.two_le_m
    have : 1 ≤ D.R.r := by unfold Ranks.r; omega
    exact_mod_cast this
  set E := Real.sqrt ((D.R.r : ℝ) ^ (hilbertNinetyConstant * (D.R.m : ℝ))) with hEd
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hH1 : 1 ≤ scalePowQuadraticExponent D large₂ Ch := by
    unfold scalePowQuadraticExponent; exact Real.one_le_rpow hb (by positivity)
  have hEb : E ≤ large₂.sc.b ^ ((D.R.m : ℝ) ^ 2) := by
    rw [hEd]
    refine Real.sqrt_le_iff.2 ⟨Real.rpow_nonneg hb0.le _, hn.trans (le_of_eq ?_)⟩
    rw [← Real.rpow_mul_natCast hb0.le]
    congr 1
    push_cast
    ring
  have hBH : large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) * E ≤ scalePowQuadraticExponent D large₂ Ch := by
    unfold scalePowQuadraticExponent
    calc large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) * E
        ≤ large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) * large₂.sc.b ^ ((D.R.m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hEb (Real.rpow_nonneg hb0.le _)
      _ = large₂.sc.b ^ ((CDl + 1) * (D.R.m : ℝ) ^ 2) := by
          rw [← Real.rpow_add hb0]; congr 1; ring
      _ ≤ large₂.sc.b ^ (Ch * (D.R.m : ℝ) ^ 2) :=
          Real.rpow_le_rpow_of_exponent_le hb (mul_le_mul_of_nonneg_right hCh (by positivity))
  have hd0 : ‖Dmin D.R.k D.R.rS W.z W.z' γ 0‖ ≤ scalePowQuadraticExponent D large₂ Ch := by
    have : Dmin D.R.k D.R.rS W.z W.z' γ 0 = 1 := by
      unfold Dmin
      exact Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)
    rw [this, norm_one]; exact hH1
  unfold sizeV
  refine threshold_bound_size_decay D.R.rS q (fun l => ‖Dmin D.R.k D.R.rS W.z W.z' γ l‖) (scalePowQuadraticExponent D large₂ Ch)
    (large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) * E) _ _ hH1 hd0 (mul_nonneg (Real.rpow_nonneg hb0.le _) hE0) hBH hM0
    (hJ (lamD D τ) S (by rw [hl00]; exact hR0) hGS) (fun l => ?_)
  have hle : (l : ℕ) ≤ D.R.rS + 1 := Nat.le_of_lt_succ l.isLt
  have hlmN : (l : ℕ) ≤ D.R.m := by
    have := rank_eq_two_mul_add_two D
    omega
  have hlm : ((l : ℕ) : ℝ) ≤ D.R.m := by exact_mod_cast hlmN
  have hrange : (q : ℝ) * ((l : ℕ) : ℝ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 := by
    have h1 : (q : ℝ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 2 :=
      le_trans hq (by gcongr)
    calc (q : ℝ) * ((l : ℕ) : ℝ) ≤ (Cn * D.R.k * (D.R.m : ℝ) ^ 2) * D.R.m :=
          mul_le_mul h1 hlm (Nat.cast_nonneg _) (by positivity)
      _ = Cn * D.R.k * (D.R.m : ℝ) ^ 3 := by ring
  have hit := degree_ratio_iteration_alt D large₂ hA2 hH0 τ w w' hTT θ hθ W hGW (l : ℕ) hle μsec hμ γ p hRel θ' hθ' νR hν
    (fun A' => Real.sqrt (A'.deg / K)) E M hE0 hM0 (fun _ => Real.sqrt_nonneg _)
    (fun lam'' A' hr hA' => by
      rw [hjh lam'' A' hr hA']
      exact mul_le_mul_of_nonneg_left (hJ lam'' A' hr hA') (Real.sqrt_nonneg _))
    (fun lam'' A₁ hr hA₁ I s hc hs A₂ hA₂ => by
      have h1 := hDeg hH0 τ w w' hTT θ hθ W hGW lam'' hr A₁ hA₁ I s hs A₂ hA₂
      have hd1 := formal_degree_pos D hA₁
      have h2 : (D.R.r : ℝ) ^ (hilbertNinetyConstant * (I.card : ℝ)) ≤ (D.R.r : ℝ) ^ (hilbertNinetyConstant * (D.R.m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hr1 (mul_le_mul_of_nonneg_left (by rw [hc]; exact hlm) hilbertNinetyConstant_pos)
      have h3 : A₂.deg ≤ (D.R.r : ℝ) ^ (hilbertNinetyConstant * (D.R.m : ℝ)) * A₁.deg := by
        rw [← div_le_iff₀ hd1]; exact h1.trans h2
      rw [hEd, ← Real.sqrt_mul (Real.rpow_nonneg (by linarith) _)]
      refine Real.sqrt_le_sqrt ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h3 hK0.le)
    q (lamD D τ) S hGS (by rw [hl00, zero_add]; exact hrange)
  have hDe : DminN W.z W.z' γ (l : ℕ) = Dmin D.R.k D.R.rS W.z W.z' γ l := by
    unfold DminN; rw [dif_pos l.isLt]
  rw [hDe, hjh (lamD D τ) S (by rw [hl00]; exact hR0) hGS] at hit
  have hc0 : 0 < Real.sqrt (S.deg / K) := Real.sqrt_pos.2 (div_pos (formal_degree_pos D hGS) hK0)
  have h5 : Real.sqrt (S.deg / K) * (‖S.J νR γ‖ * ‖Dmin D.R.k D.R.rS W.z W.z' γ l‖ ^ q) ≤
      Real.sqrt (S.deg / K) * (M * (large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) * E) ^ q) := by
    calc _ = ‖Dmin D.R.k D.R.rS W.z W.z' γ l‖ ^ q * (Real.sqrt (S.deg / K) * ‖S.J νR γ‖) := by ring
      _ ≤ _ := hit
      _ = _ := by ring
  exact le_of_mul_le_mul_left h5 hc0
end Formalism.MainNotions.BridgeLemma
