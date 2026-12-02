-- Prove2me | solution 1 for Gp91.GlobalTheory.BesselDegree.haar_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:27:04.942838+00:00
-- url     : https://prove2.me/submissions/21b114a0-b89b-4a00-831c-e6b229961236

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9a.hex_7a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_CayleyExistsAndAny
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Theorems.hex_8f.hex_e1.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_lmul_cont
import Theorems.hex_58.hex_6d.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_lmul_phi
import Theorems.hex_3a.hex_de.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_phi_closedEmbedding
import Theorems.hex_c1.hex_a3.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_phi_measurable
import Theorems.hex_84.hex_41.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_phi_range
import Theorems.hex_ef.hex_52.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_phi_range_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_53.hex_a1.Thm_Formalism_QuantumDeterminants_uHConj
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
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
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.BesselDegree
open Formalism.FourierDecayAlt.P.HaarUniquenessConjugation
namespace Gp91.GlobalTheory.BesselDegree
theorem _root_.solution {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r} (hP : IsUnit P.det)
    (hH : Pᴴ * Formalism.REAL.Jm ε * P = Formalism.QuantumDeterminants.Hpk k r) (ν : Measure (Formalism.QuantumDeterminants.Mt k r))
    (hν : PI.BesselPeriodGGP.IsHaarOn (GG k r) ν) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ν = c • (Formalism.REAL.muG ε).map (phi ε P) := by
  have hE := Formalism.REAL.isClosedEmbeddingMatrix
  have hC := Formalism.QuantumDeterminants.uHConj
  obtain ⟨hσ, h0, hconc, hleft⟩ := hν
  have hm := phi_measurable (ε := ε) hE hP
  have hce := phi_closedEmbedding (ε := ε) hE hP
  have hme : MeasurableEmbedding (phi ε P) := hce.measurableEmbedding
  have hr := phi_range hE hC hP hH
  have h2 : (ν.comap (phi ε P)).map (phi ε P) = ν := by
    rw [hme.map_comap]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff, hr]
    exact hconc
  have hsf : SigmaFinite (ν.comap (phi ε P)) :=
    SigmaFinite.of_map _ hm.aemeasurable (by rw [h2]; exact hσ)
  have hinv : (ν.comap (phi ε P)).IsMulLeftInvariant := ⟨fun u => by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul u) hs, hme.comap_apply, hme.comap_apply]
    have hu : Matrix.of (phi ε P u) ∈ GG k r := (phi_range_iff hE hC hP hH _).1 ⟨u, rfl⟩
    have h1 := hleft _ hu
    have hs' : MeasurableSet (phi ε P '' s) := hme.measurableSet_image.2 hs
    conv_rhs => rw [← h1, Measure.map_apply (lmul_cont _).measurable hs']
    congr 1
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨u * w, hw, (lmul_phi hP u w).symm⟩
    · rintro ⟨v, hv, hx⟩
      refine ⟨u⁻¹ * v, by simpa using hv, ?_⟩
      have h2 : Formalism.QuantumDeterminants.lmulM (phi ε P u⁻¹) (Formalism.QuantumDeterminants.lmulM (phi ε P u) x) = x := by
        have h3 : (Matrix.of (phi ε P u⁻¹) : Mx k r) * Matrix.of (phi ε P u) = 1 := by
          have := lmul_phi hP u⁻¹ u
          rw [inv_mul_cancel] at this
          refine Eq.trans this ?_
          show P⁻¹ * (1 : Mx k r) * P = 1
          rw [Matrix.mul_one, Matrix.nonsing_inv_mul P hP]
        show (Matrix.of (phi ε P u⁻¹) : Mx k r) * (Matrix.of (phi ε P u) * Matrix.of x) = Matrix.of x
        rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
      rw [← lmul_phi hP, hx]; exact h2⟩
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts (Formalism.REAL.UJ ε)) := inferInstance
  have e1 := Measure.haarMeasure_unique (ν.comap (phi ε P)) K
  have e2 := Measure.haarMeasure_unique (Formalism.REAL.muG ε) K
  have hb0 : Formalism.REAL.muG ε K ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
  have hbt : Formalism.REAL.muG ε K ≠ ∞ := K.isCompact.measure_lt_top.ne
  set a := (ν.comap (phi ε P)) K with ha
  set b := Formalism.REAL.muG ε K with hb
  have e3 : ν.comap (phi ε P) = (a / b) • Formalism.REAL.muG ε := by
    rw [e1, e2, smul_smul, ENNReal.div_mul_cancel hb0 hbt]
  have hc0 : a / b ≠ 0 := by
    intro h
    rw [h, zero_smul] at e3
    rw [e3, Measure.map_zero] at h2
    exact h0 h2.symm
  have hct : a / b ≠ ∞ := by
    intro h
    have hz : ∀ i, Formalism.REAL.muG ε (spanningSets (ν.comap (phi ε P)) i) = 0 := by
      intro i
      have h4 := measure_spanningSets_lt_top (ν.comap (phi ε P)) i
      have h5 : (ν.comap (phi ε P)) (spanningSets (ν.comap (phi ε P)) i) =
          ∞ * Formalism.REAL.muG ε (spanningSets (ν.comap (phi ε P)) i) := by
        have := congrArg (fun m : Measure (Formalism.REAL.UJ ε) => m (spanningSets (ν.comap (phi ε P)) i)) e3
        simpa only [h, Measure.smul_apply, smul_eq_mul] using this
      by_contra hne
      rw [h5, ENNReal.top_mul hne] at h4
      exact lt_irrefl _ h4
    have h6 := measure_iUnion_null hz
    rw [iUnion_spanningSets] at h6
    exact hb0 (measure_mono_null (Set.subset_univ _) h6)
  refine ⟨a / b, hc0, hct, ?_⟩
  rw [← Measure.map_smul, ← e3, h2]
end Gp91.GlobalTheory.BesselDegree
