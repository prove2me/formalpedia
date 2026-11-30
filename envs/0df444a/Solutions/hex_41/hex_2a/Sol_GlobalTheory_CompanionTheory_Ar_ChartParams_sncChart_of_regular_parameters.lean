-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartParams.sncChart_of_regular_parameters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:40.387379+00:00
-- url     : https://prove2.me/submissions/18e5b8f0-dc38-4421-9af0-37d968fcca16

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_5a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionRegularLocalRingStatement
import Definitions.hex_4b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCoverAndCone
import Definitions.hex_8e.hex_6f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_AnChart
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_04.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterAlgRes
import Definitions.hex_db.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterMinor
import Definitions.hex_a6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularLocalChartCoords
import Theorems.hex_aa.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_ChartParams_eval_unren_eq_zero
import Theorems.hex_84.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_ChartParams_analyticOnNhd_rescale
import Theorems.hex_e4.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_ChartParams_eq_zero_of_fderiv_eq_zero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7a.hex_1e.Thm_ReciprocityTheory_AnForm_R_conePts_of_chartIdeal
import Theorems.hex_e3.hex_45.Thm_ReciprocityTheory_AnForm_R_exists_holo_coords
import Theorems.hex_c1.hex_df.Thm_ReciprocityTheory_AnForm_R_mem_conePts_iff_chartIdeal
import Theorems.hex_9b.hex_d0.Thm_ReciprocityTheory_AnForm_R_renPt_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_90.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_iff_conePts_pC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartParams
namespace GlobalTheory.CompanionTheory.Ar.ChartParams
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (P : Ideal (MRing J))
    (hP : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal (pC P)) (n : ℕ) (Bd : Set ((Σ k, J k) → ℂ)) (c : (k : K) → J k)
    (w : (Σ k, J k) → ℂ), w ∈ mcPts P → (∀ k, w ⟨k, c k⟩ ≠ 0) →
    ∀ (a : ℕ) (r : Fin n → MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ)
      (h : MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ)
      [IsRegularLocalRing (ReciprocityTheory.AnForm.R.locRing (Cmp.SncRes.ideal (pC P) c)
        (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w)))],
    ringKrullDim (ReciprocityTheory.AnForm.R.locRing (Cmp.SncRes.ideal (pC P) c)
      (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w))) = n → a ≤ n →
    Ideal.span (Set.range fun i => algebraMap _ (ReciprocityTheory.AnForm.R.locRing (Cmp.SncRes.ideal (pC P) c)
      (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w))) (r i)) =
      Ideal.map (algebraMap _ (ReciprocityTheory.AnForm.R.locRing (Cmp.SncRes.ideal (pC P) c)
        (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w))))
        (ReciprocityTheory.AnForm.R.ptIdeal (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w))) →
    (∀ i, eval (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w)) (r i) = 0) →
    eval (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w)) h ≠ 0 →
    (∀ v ∈ ReciprocityTheory.AnForm.R.zeroSet (Cmp.SncRes.ideal (pC P) c), eval v h ≠ 0 →
      ((fun q => v (Fintype.equivFin (Σ k, J k) q)) ∈ Bd ↔ ∃ i : Fin n, (i : ℕ) < a ∧ eval v (r i) = 0)) →
    ∃ (χ : SncChart P n Bd) (O : Set ((Σ k, J k) → ℂ)), IsOpen O ∧ w ∈ O ∧
      ∀ z ∈ O ∩ mcPts P, ∃ t : Fin n → ℂ, ‖t‖ ≤ 1 / 2 ∧ ∃ c' : K → ℂ, (∀ k, c' k ≠ 0) ∧
        z = torusSmul c' (χ.γ t) := by
  intro K _ J _ P hP n Bd c w hw hwc a r h _ hdim haN hspan hr0 hh0 hbd
  classical
  set I := Cmp.SncRes.ideal (pC P) c with hI
  set p := ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c w) with hp
  have hcone : ∀ z, z ∈ mcPts P → (∀ k, z ⟨k, c k⟩ ≠ 0) →
      ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c z) ∈ ReciprocityTheory.AnForm.R.zeroSet I := by
    intro z hz hzc
    have h1 := (ReciprocityTheory.AnForm.R.mem_conePts_iff_chartIdeal hP c z hzc).1
      ((mem_mcPts_iff_conePts_pC P z).1 hz)
    exact ReciprocityTheory.AnForm.R.renPt_zero _ _ h1
  have hpz : p ∈ ReciprocityTheory.AnForm.R.zeroSet I := hcone w hw hwc
  obtain ⟨U, V, g, hU, hpU, hV, hg, hbij, hrg⟩ :=
    ReciprocityTheory.AnForm.R.exists_holo_coords I p n hdim r hspan

  have hsolve : ∀ v ∈ U ∩ ReciprocityTheory.AnForm.R.zeroSet I,
      ReciprocityTheory.AnForm.R.evalFam r v ∈ V ∧ g (ReciprocityTheory.AnForm.R.evalFam r v) = v := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hbij.surjOn hv
    rw [hrg u hu]
    exact ⟨hu, rfl⟩
  have hr0' : ReciprocityTheory.AnForm.R.evalFam r p = 0 := funext hr0
  obtain ⟨h0V, hg0⟩ := hsolve p ⟨hpU, hpz⟩
  rw [hr0'] at h0V hg0

  have hcont0 : ContinuousAt g 0 := (hg 0 h0V).continuousAt
  have hnear : ∀ᶠ u in nhds (0 : Fin n → ℂ), u ∈ V ∧ eval (g u) h ≠ 0 := by
    have hVn : ∀ᶠ u in nhds (0 : Fin n → ℂ), u ∈ V := hV.mem_nhds h0V
    refine hVn.and ?_
    have hc : ContinuousAt (fun u => eval (g u) h) 0 :=
      (MvPolynomial.continuous_eval h).continuousAt.comp hcont0
    refine hc.eventually_ne ?_
    rw [hg0]; exact hh0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have hεV : Metric.ball (0 : Fin n → ℂ) ε ⊆ V := fun u hu => (hball u hu).1
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hsc : ∀ t ∈ Metric.ball (0 : Fin n → ℂ) 1, (ε : ℂ) • t ∈ Metric.ball (0 : Fin n → ℂ) ε := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_smul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith
  let e := Fintype.equivFin (Σ k, J k)
  let gm : (Fin n → ℂ) → (Σ k, J k) → ℂ := fun t q => g ((ε : ℂ) • t) (e q)

  have hzs : ∀ t ∈ Metric.ball (0 : Fin n → ℂ) 1, g ((ε : ℂ) • t) ∈ ReciprocityTheory.AnForm.R.zeroSet I :=
    fun t ht => (hbij.mapsTo (hεV (hsc t ht))).2
  have hchart : ∀ t ∈ Metric.ball (0 : Fin n → ℂ) 1,
      gm t ∈ ReciprocityTheory.AnForm.R.conePts (pC P) ∧ ∀ k, gm t ⟨k, c k⟩ = 1 := by
    intro t ht
    have h1 := ReciprocityTheory.AnForm.R.conePts_of_chartIdeal hP c (gm t)
      (eval_unren_eq_zero _ _ (hzs t ht))
    exact ⟨h1.1, h1.2.1⟩
  have hcoord : ∀ t ∈ Metric.ball (0 : Fin n → ℂ) 1,
      ReciprocityTheory.AnForm.R.evalFam r (g ((ε : ℂ) • t)) = (ε : ℂ) • t :=
    fun t ht => hrg _ (hεV (hsc t ht))
  have han : AnalyticOnNhd ℂ gm (Metric.ball 0 1) := fun t ht =>
    AnalyticAt.pi (f := fun q s => g ((ε : ℂ) • s) (e q))
      (analyticOnNhd_rescale e g V hg ε hεV hε t ht)
  refine ⟨SncChart.mk gm a haN han ?_ ?_ ?_ ?_, {z | (∀ k, z ⟨k, c k⟩ ≠ 0) ∧
              ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c z) ∈ U ∧
              ‖ReciprocityTheory.AnForm.R.evalFam r (ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c z))‖ < ε / 2},
            ?_, ⟨hwc, hpU, ?_⟩, ?_⟩
  · exact fun t ht => (mem_mcPts_iff_conePts_pC P _).2 (hchart t ht).1
  · intro t ht v ⟨c', hc'⟩
    have hdiff : DifferentiableAt ℂ gm t := (han t ht).differentiableAt
    have hcomp : ∀ k, c' k = 0 := by
      intro k
      have h1 := congrFun hc' ⟨k, c k⟩
      have h2 : (fun s => gm s ⟨k, c k⟩) =ᶠ[nhds t] fun _ => (1 : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs using (hchart s hs).2 k
      have h3 : HasFDerivAt (fun s => gm s ⟨k, c k⟩)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : (Σ k, J k) => ℂ) ⟨k, c k⟩).comp
            (fderiv ℂ gm t)) t :=
        (hasFDerivAt_pi'.1 hdiff.hasFDerivAt) ⟨k, c k⟩
      have h4 := h3.unique ((hasFDerivAt_const (1 : ℂ) t).congr_of_eventuallyEq h2)
      have h5 := congrArg (fun L => L v) h4
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.zero_apply] at h5
      rw [h1] at h5
      simpa [torusSmul, (hchart t ht).2 k] using h5
    have hzero : fderiv ℂ gm t v = 0 := by
      rw [hc']; funext q; simp [torusSmul, hcomp q.1]
    refine eq_zero_of_fderiv_eq_zero e r gm (ε : ℂ) hεc t hdiff ?_ v hzero
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
    have : (fun j => gm s (e.symm j)) = g ((ε : ℂ) • s) := by
      funext j; simp [gm]
    rw [this]
    exact hcoord s hs
  · intro t ht t' ht' c' hc' he
    have hone : ∀ k, c' k = 1 := by
      intro k
      have h1 := congrFun he ⟨k, c k⟩
      simpa [torusSmul, (hchart t ht).2 k, (hchart t' ht').2 k] using h1.symm
    have hgg : g ((ε : ℂ) • t) = g ((ε : ℂ) • t') := by
      funext j
      have h1 := congrFun he (e.symm j)
      simpa [gm, torusSmul, hone] using h1
    have h2 := (hcoord t ht).symm.trans ((congrArg _ hgg).trans (hcoord t' ht'))
    exact smul_right_injective _ hεc h2
  · intro t ht
    have h1 := hbd (g ((ε : ℂ) • t)) (hzs t ht) (hball _ (hsc t ht)).2
    refine h1.trans ?_
    have h2 : ∀ i, eval (g ((ε : ℂ) • t)) (r i) = (ε : ℂ) * t i := fun i =>
      congrFun (hcoord t ht) i
    simp only [h2, mul_eq_zero, hεc, false_or]
  · have hA : IsOpen {z : (Σ k, J k) → ℂ | ∀ k, z ⟨k, c k⟩ ≠ 0} := by
      have : {z : (Σ k, J k) → ℂ | ∀ k, z ⟨k, c k⟩ ≠ 0} = ⋂ k, {z | z ⟨k, c k⟩ ≠ 0} := by
        ext z; simp
      rw [this]
      exact isOpen_iInter_of_finite fun k => isOpen_ne_fun (continuous_apply _) continuous_const
    have hf : ContinuousOn (fun z : (Σ k, J k) → ℂ =>
        ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c z))
        {z : (Σ k, J k) → ℂ | ∀ k, z ⟨k, c k⟩ ≠ 0} := by
      refine continuousOn_pi.2 fun j => ?_
      simp only [ReciprocityTheory.AnForm.R.renPt, ReciprocityTheory.AnForm.R.affCoord, Function.comp_apply]
      exact (continuous_apply _).continuousOn.div (continuous_apply _).continuousOn
        fun z hz => hz _
    have hev : Continuous (ReciprocityTheory.AnForm.R.evalFam r) :=
      continuous_pi fun l => MvPolynomial.continuous_eval (p := r l)
    have hT : IsOpen (U ∩ ReciprocityTheory.AnForm.R.evalFam r ⁻¹' {u | ‖u‖ < ε / 2}) :=
      hU.inter (isOpen_lt continuous_norm continuous_const |>.preimage hev)
    have := hf.isOpen_inter_preimage hA hT
    exact this
  · show ‖ReciprocityTheory.AnForm.R.evalFam r p‖ < ε / 2
    rw [hr0', norm_zero]; positivity
  · rintro z ⟨⟨hzc, hzU, hzn⟩, hzm⟩
    obtain ⟨hv1, hv2⟩ := hsolve _ ⟨hzU, hcone z hzm hzc⟩
    set v := ReciprocityTheory.AnForm.R.renPt (ReciprocityTheory.AnForm.R.affCoord c z) with hv
    set u := ReciprocityTheory.AnForm.R.evalFam r v with hu
    refine ⟨(ε : ℂ)⁻¹ • u, ?_, fun k => z ⟨k, c k⟩, hzc, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      rw [inv_mul_le_iff₀ hε]
      linarith
    · funext q
      show z q = z ⟨q.1, c q.1⟩ * g ((ε : ℂ) • (ε : ℂ)⁻¹ • u) (e q)
      rw [smul_inv_smul₀ hεc, hv2]
      have hvq : v (e q) = ReciprocityTheory.AnForm.R.affCoord c z q := by
        show ReciprocityTheory.AnForm.R.affCoord c z (e.symm (e q)) = _
        rw [Equiv.symm_apply_apply]
      rw [hvq]
      simp only [ReciprocityTheory.AnForm.R.affCoord]
      rw [mul_div_cancel₀ _ (hzc q.1)]
end GlobalTheory.CompanionTheory.Ar.ChartParams
