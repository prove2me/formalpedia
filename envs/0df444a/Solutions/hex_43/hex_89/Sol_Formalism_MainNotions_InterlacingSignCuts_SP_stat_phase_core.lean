-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.SP.stat_phase_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:01:30.611369+00:00
-- url     : https://prove2.me/submissions/0edd8960-447d-4dfc-aefb-42bae73cfb6c

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_fc.hex_5b.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_division
import Theorems.hex_0a.hex_41.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_assemble
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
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
open MeasureTheory Complex Filter Set Topology
open scoped ContDiff Real
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.SP
namespace Formalism.MainNotions.InterlacingSignCuts.SP
theorem _root_.solution (a : ℝ → ℂ) (φ : ℝ → ℝ) (x₀ : ℝ) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hφ : ContDiff ℝ ∞ φ) (h1 : deriv φ x₀ = 0) (h2 : deriv (deriv φ) x₀ ≠ 0)
    (h3 : ∀ x ∈ tsupport a, x ≠ x₀ → deriv φ x ≠ 0) (σ μ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ)
    (hσμ : σ * deriv (deriv φ) x₀ = μ) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ‖Iph φ l a - cexp (I * ((l : ℂ) * (φ x₀ : ℂ))) *
        (((√(2 * π / l) : ℝ) : ℂ) * cexp (I * (π * σ / 4))) * (a x₀ / (√μ : ℝ))‖ ≤ C / (l * √l) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num

  obtain ⟨φ₁, hφ₁, eφ₁, vφ₁⟩ := division φ hφ x₀
  obtain ⟨h, hh, eh, -⟩ := division φ₁ hφ₁ x₀
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  obtain ⟨φ₂, hφ₂, eφ₂, vφ₂⟩ := division (deriv φ) hφ' x₀
  have eq1 : ∀ x, φ x = φ x₀ + (x - x₀) ^ 2 * h x := by
    intro x
    rw [eφ₁ x, eh x, vφ₁, h1]
    simp only [smul_eq_mul]
    ring
  have eq2 : ∀ x, deriv φ x = (x - x₀) * φ₂ x := by
    intro x
    rw [eφ₂ x, h1]
    simp
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  have hh'c : Continuous (deriv h) := hh.continuous_deriv (by simp)
  have eq3 : ∀ x, deriv φ x = 2 * (x - x₀) * h x + (x - x₀) ^ 2 * deriv h x := by
    intro x
    have a1 : HasDerivAt (fun x : ℝ => (x - x₀) ^ 2) (2 * (x - x₀)) x := by
      have a0 : HasDerivAt (fun x : ℝ => x - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have hm : HasDerivAt (fun z : ℝ => (z - x₀) * (z - x₀)) (1 * (x - x₀) + (x - x₀) * 1) x := a0.mul a0
      have e : (fun z : ℝ => (z - x₀) ^ 2) = fun z => (z - x₀) * (z - x₀) := by ext z; ring
      have e2 : 2 * (x - x₀) = 1 * (x - x₀) + (x - x₀) * 1 := by ring
      rw [e, e2]
      exact hm
    have a2 : HasDerivAt (fun x : ℝ => φ x₀ + (x - x₀) ^ 2 * h x)
        (2 * (x - x₀) * h x + (x - x₀) ^ 2 * deriv h x) x := (a1.mul (hhd x).hasDerivAt).const_add _
    exact (a2.congr_of_eventuallyEq (Eventually.of_forall eq1)).deriv
  have eq4 : φ₂ = fun x => 2 * h x + (x - x₀) * deriv h x := by
    have hc := hh.continuous
    apply Continuous.ext_on (dense_compl_singleton x₀) hφ₂.continuous (by fun_prop)
    intro x hx
    have hx' : x - x₀ ≠ 0 := sub_ne_zero.2 hx
    apply mul_left_cancel₀ hx'
    have := (eq2 x).symm.trans (eq3 x)
    linear_combination this
  have vh2 : 2 * h x₀ = deriv (deriv φ) x₀ := by
    have := congrFun eq4 x₀
    simp only [sub_self, zero_mul, add_zero] at this
    rw [← vφ₂, this]
  have hk0 : 2 * σ * h x₀ = μ := by rw [← hσμ, ← vh2]; ring

  have hopen : IsOpen {x : ℝ | μ / 2 < 2 * σ * h x ∧ φ₂ x ≠ 0} := by
    have hc := hh.continuous
    exact (isOpen_lt continuous_const (continuous_const.mul hc)).inter
      (isOpen_ne_fun hφ₂.continuous continuous_const)
  have hmem : x₀ ∈ {x : ℝ | μ / 2 < 2 * σ * h x ∧ φ₂ x ≠ 0} :=
    ⟨by rw [hk0]; linarith, by rw [vφ₂]; exact h2⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen x₀ hmem
  let χ : ContDiffBump x₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  set k : ℝ → ℝ := fun x => χ x * (2 * σ * h x) + (1 - χ x) * μ with hkdef
  have hk : ContDiff ℝ ∞ k :=
    (χ.contDiff.mul (contDiff_const.mul hh)).add ((contDiff_const.sub χ.contDiff).mul contDiff_const)
  have hkge : ∀ x, μ / 2 ≤ k x := by
    intro x
    by_cases hx : x ∈ Metric.ball x₀ ρ
    · have b1 := (hball hx).1
      have c0 : 0 ≤ χ x := χ.nonneg
      have c1 : χ x ≤ 1 := χ.le_one
      simp only [hkdef]
      nlinarith
    · have : χ x = 0 := χ.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using hx)
      simp only [hkdef, this]
      linarith
  have hkpos : ∀ x, 0 < k x := fun x => lt_of_lt_of_le (by positivity) (hkge x)
  have hsk : ContDiff ℝ ∞ (fun x => √(k x)) := hk.sqrt fun x => (hkpos x).ne'
  set y : ℝ → ℝ := fun x => (x - x₀) * √(k x) with hydef
  have hy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).mul hsk
  have hy' : ContDiff ℝ ∞ (deriv y) := (contDiff_infty_iff_deriv.1 hy).2
  have hyd : Differentiable ℝ y := hy.differentiable (by simp)
  have hχ1 : ∀ x, |x - x₀| ≤ ρ / 2 → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hx)
  have hkx0 : k x₀ = μ := by
    have : χ x₀ = 1 := hχ1 x₀ (by simp; positivity)
    simp only [hkdef, this]
    linarith
  have hy'0 : deriv y x₀ = √μ := by
    have d1 : HasDerivAt (fun x : ℝ => x - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
    have d2 : DifferentiableAt ℝ (fun x => √(k x)) x₀ := (hsk.differentiable (by simp)) x₀
    have := (d1.mul d2.hasDerivAt).deriv
    simp only [sub_self, zero_mul, add_zero, one_mul, hkx0] at this
    exact this
  have hy0 : y x₀ = 0 := by simp [hydef]
  have hs2 : 0 < √(μ / 2) := Real.sqrt_pos.2 (by positivity)
  have hyabs : ∀ x, |x - x₀| * √(μ / 2) ≤ |y x| := by
    intro x
    simp only [hydef]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (k x))]
    gcongr
    exact hkge x
  set ε : ℝ := ρ / 2 * √(μ / 2) with hεdef
  have hε : 0 < ε := by positivity
  let η₀ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  set η : ℝ → ℂ := fun v => ((η₀ v : ℝ) : ℂ) with hηdef
  have hη : ContDiff ℝ ∞ η := Complex.ofRealCLM.contDiff.comp η₀.contDiff
  have hηc : HasCompactSupport η := η₀.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hη0 : η 0 = 1 := by
    have : η₀ 0 = 1 := η₀.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp only [hηdef, this, Complex.ofReal_one]
  have hsupp0 : ∀ v, η₀ v ≠ 0 → |v| < ε := by
    intro v hv
    have : v ∈ Metric.ball (0 : ℝ) ε := by
      have := η₀.support_eq
      rw [← this]; exact hv
    simpa [Real.dist_eq] using this
  have hnear : ∀ x, η₀ (y x) ≠ 0 → |x - x₀| < ρ / 2 := by
    intro x hx
    have := (hyabs x).trans_lt (hsupp0 _ hx)
    exact lt_of_mul_lt_mul_right this hs2.le
  have hphase : ∀ x, η₀ (y x) ≠ 0 → φ x = φ x₀ + σ * (y x) ^ 2 / 2 := by
    intro x hx
    have hkx : k x = 2 * σ * h x := by
      simp only [hkdef, hχ1 x (hnear x hx).le]
      ring
    rw [eq1 x]
    simp only [hydef]
    rw [mul_pow, Real.sq_sqrt (hkpos x).le, hkx]
    linear_combination (-(x - x₀) ^ 2 * h x) * hσσ
  set p : ℝ → ℂ := fun x => η (y x) * ((deriv y x : ℝ) : ℂ) with hpdef
  have hp : ContDiff ℝ ∞ p := (hη.comp hy).mul (Complex.ofRealCLM.contDiff.comp hy')
  set S : Set ℝ := tsupport a ∪ Metric.closedBall x₀ (ρ / 2) with hSdef
  have hS : IsCompact S := hac.isCompact.union (isCompact_closedBall _ _)
  have hpS : Function.support p ⊆ S := by
    intro x hx
    right
    have : η₀ (y x) ≠ 0 := by
      intro h0
      apply hx
      simp [hpdef, hηdef, h0]
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact (hnear x this).le
  have hx0S : x₀ ∈ S := Or.inr (Metric.mem_closedBall_self (by positivity))
  have hφ₂S : ∀ x ∈ S, φ₂ x ≠ 0 := by
    rintro x (hx | hx)
    · by_cases hxx : x = x₀
      · rw [hxx, vφ₂]; exact h2
      · intro h0
        apply h3 x hx hxx
        rw [eq2 x, h0, mul_zero]
    · exact (hball (Metric.closedBall_subset_ball (by linarith) hx)).2
  have hp0 : p x₀ = ((√μ : ℝ) : ℂ) := by
    simp only [hpdef, hy0, hη0, hy'0, one_mul]
  have hsμ : ((√μ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hμ).ne'

  have hsub : ∀ l : ℝ, Iph φ l p = cexp (I * ((l : ℂ) * (φ x₀ : ℂ))) *
      ∫ v : ℝ, cexp (I * ((l : ℂ) * ((σ : ℂ) * (v : ℂ) ^ 2 / 2))) * η v := by
    intro l
    set G : ℝ → ℂ := fun v => cexp (I * ((l : ℂ) * ((σ : ℂ) * (v : ℂ) ^ 2 / 2))) * η v with hGdef
    have hG : Continuous G := by
      have := hη.continuous
      have h5 : Continuous fun v : ℝ => (v : ℂ) := Complex.continuous_ofReal
      fun_prop
    have e1 : ∀ x, cexp (I * ((l : ℂ) * (φ x : ℂ))) * p x =
        cexp (I * ((l : ℂ) * (φ x₀ : ℂ))) * (deriv y x • G (y x)) := by
      intro x
      by_cases hx : η₀ (y x) = 0
      · simp [hpdef, hGdef, hηdef, hx]
      · rw [hphase x hx]
        simp only [hpdef, hGdef, Complex.real_smul]
        push_cast
        rw [show I * ((l : ℂ) * ((φ x₀ : ℂ) + (σ : ℂ) * (y x : ℂ) ^ 2 / 2)) =
          I * ((l : ℂ) * (φ x₀ : ℂ)) + I * ((l : ℂ) * ((σ : ℂ) * (y x : ℂ) ^ 2 / 2)) by ring, Complex.exp_add]
        ring
    unfold Iph
    simp_rw [e1]
    rw [integral_const_mul]
    congr 1
    have s1 : Function.support (fun x => deriv y x • G (y x)) ⊆ Ioc (x₀ - ρ) (x₀ + ρ) := by
      intro x hx
      have : η₀ (y x) ≠ 0 := by
        intro h0
        apply hx
        simp [hGdef, hηdef, h0]
      have := hnear x this
      rw [abs_lt] at this
      constructor <;> linarith [this.1, this.2]
    have y1 : 2 * ε ≤ y (x₀ + ρ) := by
      have := hyabs (x₀ + ρ)
      have e : x₀ + ρ - x₀ = ρ := by ring
      have hpos : 0 ≤ y (x₀ + ρ) := by
        simp only [hydef, e]; positivity
      rw [e, abs_of_pos hρ, abs_of_nonneg hpos] at this
      calc 2 * ε = ρ * √(μ / 2) := by rw [hεdef]; ring
        _ ≤ _ := this
    have y2 : y (x₀ - ρ) ≤ -(2 * ε) := by
      have := hyabs (x₀ - ρ)
      have e : x₀ - ρ - x₀ = -ρ := by ring
      have hneg : y (x₀ - ρ) ≤ 0 := by
        simp only [hydef, e]
        have : 0 ≤ ρ * √(k (x₀ - ρ)) := by positivity
        linarith
      rw [e, abs_neg, abs_of_pos hρ, abs_of_nonpos hneg] at this
      have e2 : 2 * ε = ρ * √(μ / 2) := by rw [hεdef]; ring
      linarith
    have s2 : Function.support G ⊆ Ioc (y (x₀ - ρ)) (y (x₀ + ρ)) := by
      intro v hv
      have : η₀ v ≠ 0 := by
        intro h0
        apply hv
        simp [hGdef, hηdef, h0]
      have := hsupp0 v this
      rw [abs_lt] at this
      constructor <;> linarith [this.1, this.2]
    rw [← intervalIntegral.integral_eq_integral_of_support_subset s1,
      ← intervalIntegral.integral_eq_integral_of_support_subset s2]
    exact intervalIntegral.integral_deriv_smul_comp (fun x _ => (hyd x).hasDerivAt)
      hy'.continuous.continuousOn hG

  have hstep : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → Function.support f ⊆ S → ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧
      Function.support c ⊆ S ∧ ∀ x, f x = (f x₀ / (√μ : ℝ)) * p x + ((deriv φ x : ℝ) : ℂ) * c x := by
    intro f hf hfS
    set A : ℂ := f x₀ / (√μ : ℝ) with hA
    set F : ℝ → ℂ := fun x => f x - A * p x with hFdef
    have hF : ContDiff ℝ ∞ F := hf.sub (contDiff_const.mul hp)
    have hF0 : F x₀ = 0 := by
      simp only [hFdef, hA, hp0]
      field_simp
      ring
    have hFS : ∀ x, x ∉ S → F x = 0 := by
      intro x hxS
      have f0 : f x = 0 := by
        by_contra hne
        exact hxS (hfS hne)
      have p0 : p x = 0 := by
        by_contra hne
        exact hxS (hpS hne)
      simp only [hFdef, f0, p0]
      ring
    obtain ⟨F₁, hF₁, eF₁, -⟩ := division F hF x₀
    have eF : ∀ x, F x = (x - x₀) • F₁ x := by
      intro x
      rw [eF₁ x, hF0, zero_add]
    have hF₁S : ∀ x, x ∉ S → F₁ x = 0 := by
      intro x hxS
      have hne : x ≠ x₀ := fun e => hxS (e ▸ hx0S)
      have := eF x
      rw [hFS x hxS] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 hne)
    refine ⟨fun x => F₁ x * (((φ₂ x : ℝ) : ℂ))⁻¹, ?_, ?_, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : φ₂ x = 0
      · have hxS : x ∉ S := fun hh => hφ₂S x hh hx
        have hev : ∀ᶠ x' in 𝓝 x, x' ∉ S := hS.isClosed.isOpen_compl.mem_nhds hxS
        have : (fun x => F₁ x * (((φ₂ x : ℝ) : ℂ))⁻¹) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hev] with x' hx'
          rw [hF₁S x' hx', zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq this
      · have hc2 : ContDiff ℝ ∞ (fun x => ((φ₂ x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ₂
        exact hF₁.contDiffAt.mul (hc2.contDiffAt.inv (by exact_mod_cast hx))
    · intro x hx
      by_contra hxS
      apply hx
      show F₁ x * (((φ₂ x : ℝ) : ℂ))⁻¹ = 0
      rw [hF₁S x hxS, zero_mul]
    · intro x
      have e0 : f x = A * p x + F x := by simp only [hFdef]; ring
      rw [e0, eq2 x, eF x]
      congr 1
      by_cases hx : φ₂ x = 0
      · have hxS : x ∉ S := fun hh => hφ₂S x hh hx
        simp [hF₁S x hxS]
      · have hxc : ((φ₂ x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
        rw [Complex.real_smul]
        push_cast
        field_simp
  exact assemble φ hφ x₀ σ μ hσ S hS p hp hpS η hη hηc hη0 hsub hstep a ha
    ((subset_tsupport a).trans subset_union_left)
end Formalism.MainNotions.InterlacingSignCuts.SP
