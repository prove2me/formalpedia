-- Prove2me | solution 1 for GlobalTheory.GLDoubling.Model.rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:00:45.504262+00:00
-- url     : https://prove2.me/submissions/8870d64d-059f-49eb-9adc-0d48020d9fbe

import Mathlib
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fd.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasSumBilateral
import Theorems.hex_c5.hex_f9.Thm_GlobalTheory_GLDoubling_Model_hasSum_bilateral
import Theorems.hex_86.hex_e9.Thm_GlobalTheory_GLDoubling_Model_act_one
import Theorems.hex_81.hex_72.Thm_GlobalTheory_GLDoubling_Model_exists_unif
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_66.hex_e7.Thm_GlobalTheory_GLDoubling_hasSum_cell
import Theorems.hex_9e.hex_f0.Thm_GlobalTheory_GLDoubling_iUnion_cell
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_GLDoubling_isOpen_cell
import Theorems.hex_a6.hex_8c.Thm_GlobalTheory_GLDoubling_sphSection_io_biinv
import Theorems.hex_a0.hex_ae.Thm_GlobalTheory_GLDoubling_sphSection_torusElt
import Theorems.hex_f3.hex_b5.Thm_GlobalTheory_GLDoubling_zonal_biinv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_b6.Thm_GlobalTheory_SmGL_unrChar_uniformizer
import Theorems.hex_4b.hex_60.Thm_GlobalTheory_SplitWeil_one_lt_resCard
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
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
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
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling Formalism.UG GlobalTheory.GLDoubling
open scoped NNReal Pointwise
open GlobalTheory GlobalTheory.GLDoubling GlobalTheory.GLDoubling.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.GLDoubling.Model
theorem _root_.solution [MeasurableSpace (GL (Fin 1) k)] [BorelSpace (GL (Fin 1) k)]
    (μ : Measure (GL (Fin 1) k)) [μ.IsHaarMeasure] (hμ : μ (KO k (Fin 1)) = 1)
    (π : Representation ℂ (GL (Fin 1) k) V) (α : Fin 1 → ℂˣ) (hπ : HasSatake π α)
    (ω : GL (Fin 1) k → ℂ) (hω : IsZonal π (KO k (Fin 1)) ω) :
    ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re →
      Integrable (fun g => sphSection k (Fin 1) s (io k (Fin 1) (g, 1)) * ω g) μ ∧
      ∫ g, sphSection k (Fin 1) s (io k (Fin 1) (g, 1)) * ω g ∂μ =
        lFactor (resCard k) α (s + 1 / 2) * lFactor (resCard k) α⁻¹ (s + 1 / 2) *
          invNormFactor (resCard k) 1 s := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif (k := k)
  have hq1 : (1 : ℝ) < resCard k := by exact_mod_cast one_lt_resCard k
  have hq0 : 0 < resCard k := zero_lt_one.trans (one_lt_resCard k)
  have hqc : (resCard k : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  set M : ℝ := max ‖(α 0 : ℂ)‖ ‖(α 0 : ℂ)⁻¹‖ with hM
  have hM0 : 0 < M := lt_max_of_lt_left (norm_pos_iff.2 (α 0).ne_zero)
  refine ⟨Real.logb (resCard k) M, fun s hs => ?_⟩
  set Y : ℂ := (resCard k : ℂ) ^ (-(s + 1 / 2)) with hY
  have hMY : M * ‖Y‖ < 1 := by
    rw [hY, Complex.norm_natCast_cpow_of_pos hq0]
    have : M < (resCard k : ℝ) ^ (s.re + 1 / 2) := by
      rw [← Real.logb_lt_iff_lt_rpow hq1 hM0]; linarith
    have e : (-(s + 1 / 2)).re = -(s.re + 1 / 2) := by simp
    rw [e, Real.rpow_neg (by positivity), mul_inv_lt_iff₀ (by positivity), one_mul]
    exact this
  have h1 : ‖(α 0 : ℂ) * Y‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (by gcongr; exact le_max_left _ _) hMY
  have h2 : ‖(α 0 : ℂ)⁻¹ * Y‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (by gcongr; exact le_max_right _ _) hMY
  have hS := hasSum_bilateral (α 0).ne_zero h1 h2
  let E : {e : Fin 1 → ℤ // Antitone e} ≃ ℤ :=
    { toFun := fun e => e.1 0
      invFun := fun m => ⟨fun _ => m, antitone_const⟩
      left_inv := fun e => by ext i; simp [Subsingleton.elim i 0]
      right_inv := fun _ => rfl }
  set f : GL (Fin 1) k → ℂ := fun g => sphSection k (Fin 1) s (io k (Fin 1) (g, 1)) * ω g with hf
  have hb : ∀ g, ∀ x ∈ KO k (Fin 1), ∀ y ∈ KO k (Fin 1), f (x * g * y) = f g := fun g x hx y hy => by
    simp only [hf]
    rw [sphSection_io_biinv s g hx hy, zonal_biinv hω g hx hy]
  have hval : ∀ e : Fin 1 → ℤ, f (torusElt k (Fin 1) ϖ e) = Y ^ |e 0| * (α 0 : ℂ) ^ e 0 := fun e => by
    simp only [hf]
    rw [sphSection_torusElt hϖ]
    obtain ⟨v, -, l, -, hl, hω⟩ := hω
    have e1 : torusElt k (Fin 1) ϖ e = diagT k (Fin 1) fun _ => ϖ ^ e 0 := by
      unfold torusElt; congr 1; funext i; rw [Subsingleton.elim i 0]
    rw [hω, e1, act_one hπ, map_smul, hl, map_zpow, unrChar_uniformizer k _ hϖ, hY, ← Complex.cpow_mul_int]
    simp [add_comm]
  have hvol : ∀ e : Fin 1 → ℤ, μ (cell k (Fin 1) ϖ e) = 1 := fun e => by
    have : cell k (Fin 1) ϖ e = torusElt k (Fin 1) ϖ e • (KO k (Fin 1) : Set (GL (Fin 1) k)) := by
      ext g
      rw [cell, DoubleCoset.mem_doubleCoset]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        refine ⟨x * y, mul_mem hx hy, ?_⟩
        have hc : x * torusElt k (Fin 1) ϖ e = torusElt k (Fin 1) ϖ e * x := by
          ext i j
          simp [Matrix.mul_apply, mul_comm, Subsingleton.elim i 0, Subsingleton.elim j 0]
        show torusElt k (Fin 1) ϖ e * (x * y) = _
        rw [hc, mul_assoc]
      · rintro ⟨y, hy, rfl⟩
        exact ⟨1, one_mem _, y, hy, by simp⟩
    rw [this, measure_smul, hμ]
  have hconst : ∀ e : Fin 1 → ℤ, Set.EqOn f (fun _ => f (torusElt k (Fin 1) ϖ e)) (cell k (Fin 1) ϖ e) :=
    fun e g hg => by
      obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg
      exact hb _ x hx y hy
  have hint : Integrable f μ := by
    rw [← integrableOn_univ, ← iUnion_cell hϖ]
    refine integrableOn_iUnion_of_summable_integral_norm (fun e => ?_) ?_
    · exact (integrableOn_const (by simp [hvol])).congr_fun (hconst e.1).symm (isOpen_cell ϖ e.1).measurableSet
    · refine ((E.summable_iff (f := fun m : ℤ => ‖Y ^ |m| * (α 0 : ℂ) ^ m‖)).2 hS.summable.norm).congr
        fun e => ?_
      rw [setIntegral_congr_fun (isOpen_cell ϖ e.1).measurableSet
        (g := fun _ => ‖f (torusElt k (Fin 1) ϖ e)‖) fun g hg => congrArg norm (hconst e.1 hg)]
      simp [Measure.real, hvol, hval, E]
  refine ⟨hint, ?_⟩
  have h3 := hasSum_cell μ hϖ hint hb
  simp only [Measure.real, hvol, hval, ENNReal.toReal_one, Complex.ofReal_one, one_mul] at h3
  rw [h3.unique ((E.hasSum_iff (f := fun m : ℤ => Y ^ |m| * (α 0 : ℂ) ^ m)).2 hS)]
  have hY2 : Y ^ 2 = (resCard k : ℂ) ^ (-(2 * s + 1)) := by
    rw [hY, ← Complex.cpow_mul_nat]; congr 1; push_cast; ring
  rw [hY2]
  simp only [lFactor, invNormFactor, Finset.Icc_self, Finset.prod_singleton, Fin.prod_univ_one, Pi.inv_apply,
    Units.val_inv_eq_inv_val, Nat.cast_one, ← hY]
end GlobalTheory.GLDoubling.Model
