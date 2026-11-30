-- Prove2me | Definitions.hex_8a.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportApplyClm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportApplyClm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T01:09:01.493703+00:00
-- url     : https://prove2.me/theorems/8ab4330c-4ce1-5521-9927-2b09d640efb9
-- title:
--   Compact Support Apply Clm
-- statement:
--   Definitions and structural lemmas for Compact Support Apply Clm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactSupportApplyClm.lean

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_ac.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnFderivApply
import Definitions.hex_25.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FderivZeroApply
import Definitions.hex_42.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RdSkewEqConst
import Definitions.hex_40.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirRightLaplacianFormula
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_a5.hex_0d.Thm_GlobalTheory_CompanionTheory_LengthGL_lgFacts
import Theorems.hex_9c.hex_fe.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_fderiv_eq_zero_far
import Theorems.hex_32.hex_ed.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_toG_val
import Theorems.hex_b6.hex_1d.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_val_mem_GLs
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_contDiffOn
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_CompanionTheory_WaveSpd_OmDec_Rd_add_right
import Theorems.hex_de.hex_07.Thm_GlobalTheory_CompanionTheory_WaveSpd_OmDec_Rd_smul_right
import Theorems.hex_3f.hex_56.Thm_GlobalTheory_CompanionTheory_WaveSpd_val_mem_GLs
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.ByParts.toG_val
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.SobSecK
variable {n : ℕ}
theorem far_Rd {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (X : Mat n) {f : Mat n → V} {R : ℝ}
    (hR : ∀ y ∈ GLs n, R < lg y → f y = 0) : ∀ y ∈ GLs n, R < lg y → Rd X f y = 0 := by
  intro y hy hl
  simp only [Rd]
  rw [RCalc.ByParts.fderiv_eq_zero_far GlobalTheory.CompanionTheory.LengthGL.lgFacts hR hy hl]
  rfl
theorem cpt_Rd {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (X : Mat n) {f : Mat n → V} (hc : Cpt f) :
    Cpt (Rd X f) :=
  hc.imp fun _ h => far_Rd X h
section Int
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
theorem integrable_of_cpt {W : Type} [NormedAddCommGroup W] {h : Mat n → W} (hc : ContinuousOn h (GLs n))
    (hz : Cpt h) : Integrable (fun y : G n => h y.val) μ := by
  obtain ⟨R, hR⟩ := hz
  have hcont : Continuous fun y : G n => h y.val :=
    hc.comp_continuous Units.continuous_val fun y => RCalc.ByParts.val_mem_GLs y
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((GlobalTheory.CompanionTheory.LengthGL.lgFacts n).2.2.2.2.1 R) fun y hy => ?_)
  exact hR _ (RCalc.ByParts.val_mem_GLs y) (not_le.1 hy)
end Int
section Space
variable (n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
def Sp : Submodule ℂ (Mat n → V) where
  carrier := {f | ContDiffOn ℝ ∞ f (GLs n) ∧ Cpt f ∧ ∀ y, y ∉ GLs n → f y = 0}
  add_mem' := by
    rintro f h ⟨f1, ⟨R, f2⟩, f3⟩ ⟨h1, ⟨R', h2⟩, h3⟩
    refine ⟨f1.add h1, ⟨max R R', fun y hy hl => ?_⟩, fun y hy => ?_⟩
    · simp [f2 y hy (lt_of_le_of_lt (le_max_left _ _) hl), h2 y hy (lt_of_le_of_lt (le_max_right _ _) hl)]
    · simp [f3 y hy, h3 y hy]
  zero_mem' := ⟨contDiffOn_const, ⟨0, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨f1, ⟨R, f2⟩, f3⟩
    refine ⟨f1.const_smul c, ⟨R, fun y hy hl => ?_⟩, fun y hy => ?_⟩
    · simp [f2 y hy hl]
    · simp [f3 y hy]
variable {n V}
variable [MeasurableSpace (G n)]
def Hs (μ : Measure (G n)) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] : Type := Sp n V
variable (μ : Measure (G n))
instance : AddCommGroup (Hs μ V) := inferInstanceAs (AddCommGroup (Sp n V))
instance : Module ℂ (Hs μ V) := inferInstanceAs (Module ℂ (Sp n V))
variable {μ}
def Hs.fn (f : Hs μ V) : Mat n → V := Subtype.val (p := fun f => f ∈ Sp n V) f
theorem Hs.smooth (f : Hs μ V) : ContDiffOn ℝ ∞ f.fn (GLs n) := f.2.1
theorem Hs.cpt (f : Hs μ V) : Cpt f.fn := f.2.2.1
theorem Hs.off (f : Hs μ V) {y : Mat n} (hy : y ∉ GLs n) : f.fn y = 0 := f.2.2.2 y hy
@[simp] theorem Hs.add_fn (f h : Hs μ V) : (f + h).fn = f.fn + h.fn := rfl
@[simp] theorem Hs.smul_fn (c : ℂ) (f : Hs μ V) : (c • f).fn = c • f.fn := rfl
@[simp] theorem Hs.zero_fn : (0 : Hs μ V).fn = 0 := rfl
theorem Hs.ext_on {f h : Hs μ V} (e : Set.EqOn f.fn h.fn (GLs n)) : f = h := by
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ GLs n
  · exact e hy
  · exact (f.off hy).trans (h.off hy).symm
def toH (μ : Measure (G n)) (f : Mat n → V) (hf : ContDiffOn ℝ ∞ f (GLs n)) (hc : Cpt f) : Hs μ V :=
  ⟨(GLs n).indicator f, hf.congr fun y hy => Set.indicator_of_mem hy f,
    hc.imp fun _ h y hy hl => (Set.indicator_of_mem hy f).trans (h y hy hl),
    fun _ hy => Set.indicator_of_notMem hy f⟩
theorem toH_fn {f : Mat n → V} {hf : ContDiffOn ℝ ∞ f (GLs n)} {hc : Cpt f} {y : Mat n} (hy : y ∈ GLs n) :
    (toH μ f hf hc).fn y = f y :=
  Set.indicator_of_mem hy f
end Space
section Inner
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
theorem Hs.continuous_val (f : Hs μ V) : Continuous fun y : G n => f.fn y.val :=
  f.smooth.continuousOn.comp_continuous Units.continuous_val fun y => RCalc.ByParts.val_mem_GLs y
theorem integrable_inner (f h : Hs μ V) : Integrable (fun y : G n => ⟪f.fn y.val, h.fn y.val⟫_ℂ) μ := by
  obtain ⟨R, hR⟩ := f.cpt
  refine integrable_of_cpt μ (h := fun y => ⟪f.fn y, h.fn y⟫_ℂ)
    (f.smooth.continuousOn.inner h.smooth.continuousOn) ⟨R, fun y hy hl => ?_⟩
  simp [hR y hy hl]
theorem ip_self (f : Hs μ V) : ip μ f.fn f.fn = ((∫ y : G n, ‖f.fn y.val‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [ip, inner_self_eq_norm_sq_to_K]
  rw [← integral_complex_ofReal]
  simp
instance core : InnerProductSpace.Core ℂ (Hs μ V) where
  inner f h := ip μ f.fn h.fn
  conj_inner_symm f h := by
    simp only [ip]
    rw [← integral_conj]
    simp
  re_inner_nonneg f := by
    show 0 ≤ RCLike.re (ip μ f.fn f.fn)
    rw [ip_self]
    simpa using integral_nonneg fun y : G n => by positivity
  add_left f g h := by
    simp only [ip, Hs.add_fn, Pi.add_apply, inner_add_left]
    exact integral_add (integrable_inner f h) (integrable_inner g h)
  smul_left f h c := by
    simp only [ip, Hs.smul_fn, Pi.smul_apply, inner_smul_left]
    exact integral_const_mul _ _
  definite f hf := by
    have h0 : ∫ y : G n, ‖f.fn y.val‖ ^ 2 ∂μ = 0 := by
      have : ip μ f.fn f.fn = 0 := hf
      rw [ip_self] at this
      exact_mod_cast this
    have hint : Integrable (fun y : G n => ‖f.fn y.val‖ ^ 2) μ := by
      obtain ⟨R, hR⟩ := f.cpt
      refine integrable_of_cpt μ (h := fun y => ‖f.fn y‖ ^ 2) (f.smooth.continuousOn.norm.pow 2) ⟨R, fun y hy hl => ?_⟩
      simp [hR y hy hl]
    have h1 := (integral_eq_zero_iff_of_nonneg (fun y : G n => by positivity) hint).1 h0
    have hc : Continuous fun y : G n => ‖f.fn y.val‖ ^ 2 := (f.continuous_val.norm).pow 2
    have h2 := (Continuous.ae_eq_iff_eq μ hc continuous_const (g := fun _ => (0 : ℝ))).1 h1
    refine Hs.ext_on fun y hy => ?_
    have h3 := congrFun h2 (RCalc.ByParts.toG hy)
    simpa using h3
instance : NormedAddCommGroup (Hs μ V) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
instance : InnerProductSpace ℂ (Hs μ V) := InnerProductSpace.ofCore core.toCore
end Inner
section Ops
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [MeasurableSpace (G n)]
variable (μ : Measure (G n))
def Xop (p : Ix n) : Module.End ℂ (Hs μ V) where
  toFun f := toH μ (Rd (bs p) f.fn) (RCalc.Rd_contDiffOn _ f.smooth) (cpt_Rd _ f.cpt)
  map_add' f h := Hs.ext_on fun y hy => by
    simp only [Hs.add_fn, Pi.add_apply, toH_fn hy]
    exact OmDec.Rd_add_right _ f.smooth h.smooth hy
  map_smul' c f := Hs.ext_on fun y hy => by
    simp only [Hs.smul_fn, Pi.smul_apply, toH_fn hy, RingHom.id_apply]
    exact OmDec.Rd_smul_right _ _ f.smooth hy
variable {μ}
variable (μ)
def Lh : Module.End ℂ (Hs μ V) := -∑ p : Ix n, Xop μ p * Xop μ p
variable {μ} in
theorem smooth_alt (T : V →L[ℂ] V) (f : Hs μ V) : ContDiffOn ℝ ∞ (fun y => T (f.fn y)) (GLs n) :=
  (T.restrictScalars ℝ).contDiff.comp_contDiffOn f.smooth
variable {μ} in
theorem compact_support_apply_clm (T : V →L[ℂ] V) (f : Hs μ V) : Cpt (fun y => T (f.fn y)) :=
  f.cpt.imp fun _ h y hy hl => by show T (f.fn y) = 0; rw [h y hy hl, map_zero]
def Tm (T : V →L[ℂ] V) : Module.End ℂ (Hs μ V) where
  toFun f := toH μ (fun y => T (f.fn y)) (smooth_alt T f) (compact_support_apply_clm T f)
  map_add' f h := Hs.ext_on fun y hy => by
    simp only [Hs.add_fn, Pi.add_apply]
    rw [toH_fn hy, toH_fn hy, toH_fn hy]
    simp only [Hs.add_fn, Pi.add_apply, map_add]
  map_smul' c f := Hs.ext_on fun y hy => by
    simp only [Hs.smul_fn, Pi.smul_apply, RingHom.id_apply]
    rw [toH_fn hy, toH_fn hy]
    simp only [Hs.smul_fn, Pi.smul_apply, map_smul]
variable {μ}
end Ops
end GlobalTheory.CompanionTheory.SobSecK


