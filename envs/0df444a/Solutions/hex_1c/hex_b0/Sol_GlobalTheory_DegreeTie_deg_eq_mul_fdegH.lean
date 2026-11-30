-- Prove2me | solution 1 for GlobalTheory.DegreeTie.deg_eq_mul_fdegH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:58:29.017733+00:00
-- url     : https://prove2.me/submissions/723a193b-6300-4f77-b553-9446ae0b3f1b

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeProportional
import Theorems.hex_3f.hex_62.Thm_GlobalTheory_DegreeTie_map_phi_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_eb.hex_a2.Thm_GlobalTheory_BesselDegree_haar_eq_smul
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
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.DegreeTie
open Formalism.FourierDecayAlt.P.HaarUniquenessConjugation
namespace GlobalTheory.DegreeTie
theorem _root_.solution : Hyps → ∀ (D : D7) τ w w' θ (W : LocW D.R.k D.R.rS), cdScaleTie D → GoodW D τ w w' θ W → ∃ κ : ℝ, 0 < κ ∧ ∀ (lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W), GoodS D lam A → ∀ v : A.H, v ≠ 0 → A.deg = κ * PI.BesselPeriodGGP.fdegH W.μG A.σ v ∧ 0 < A.deg := by
  intro _ D τ w w' θ W _ hW

  by_cases hC : ∃ P0 : MatKR D.R.k D.R.rS, IsCayley D.R.k D.R.rS (epsSH D.R) P0
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro lam A hA
    obtain ⟨P, hP, -⟩ := hA.2.2.2.2.2.2.2.2.2.2
    exact absurd ⟨P, hP⟩ hC
  obtain ⟨P0, hP0⟩ := hC
  have hP0det : IsUnit P0.det := (Matrix.isUnit_iff_isUnit_det P0).1 hP0.1
  obtain ⟨c, hc0, hctop, hμ⟩ :=
    GlobalTheory.BesselDegree.haar_eq_smul (ε := epsSH D.R) hP0det hP0.2 W.μG hW.2.2.2.2.2.2.1
  set cd : NNReal := D.s.cdScale _ (epsSH D.R) with hcd_def

  have hI : ∀ (P : MatKR D.R.k D.R.rS), IsCayley D.R.k D.R.rS (epsSH D.R) P →
      ∀ (F : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS → ℝ),
        ∫ x, F x ∂W.μG = c.toReal * ∫ u, F (phi (epsSH D.R) P u) ∂(Formalism.REAL.muG (epsSH D.R)) := by
    intro P hP F
    have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).1 hP.1)
    have hPP' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).1 hP.1)
    let h : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ ≃ₜ
        Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ :=
      { toFun := fun x => P⁻¹ * x * P
        invFun := fun x => P * x * P⁻¹
        left_inv := fun x => by
          simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]
          rw [Matrix.mul_assoc, hPP, Matrix.mul_one]
        right_inv := fun x => by
          simp only [← Matrix.mul_assoc, hPP', Matrix.one_mul]
          rw [Matrix.mul_assoc, hPP', Matrix.mul_one]
        continuous_toFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
        continuous_invFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
    have hemb : Topology.IsClosedEmbedding (phi (epsSH D.R) P) :=
      h.isClosedEmbedding.comp (Formalism.REAL.isClosedEmbeddingMatrix _ (epsSH D.R)).1
    rw [hμ, map_phi_eq hP0 hP, integral_smul_measure, smul_eq_mul,
      hemb.measurableEmbedding.integral_map]
  by_cases hcd : cd = 0
  · refine ⟨1, one_pos, ?_⟩
    intro lam A hA v hv
    obtain ⟨P, -, hF⟩ := hA.2.2.2.2.2.2.2.2.2.2
    have h2 := (hF.2 v v v v).2
    rw [← hcd_def] at h2
    rw [hcd, ENNReal.coe_zero, zero_smul, integral_zero_measure] at h2
    have hv' : (⟪v, v⟫_ℂ : ℂ) ≠ 0 := inner_self_ne_zero.2 hv
    have hd : (A.deg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hF.1.ne'
    exact absurd h2.symm (div_ne_zero (mul_ne_zero hv' hv') hd)
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  have hcdpos : (0 : ℝ) < cd := by
    rw [NNReal.coe_pos]; exact pos_iff_ne_zero.2 hcd
  refine ⟨c.toReal / cd, div_pos hcpos hcdpos, ?_⟩
  intro lam A hA v hv
  obtain ⟨P, hP, hF⟩ := hA.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, hF.1⟩
  have h2 := (hF.2 v v v v).2
  rw [← hcd_def] at h2

  set J := ∫ u, ‖⟪v, A.σ (P⁻¹ * ((u : (Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ)ˣ) :
      Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ) * P) v⟫_ℂ‖ ^ 2
      ∂(Formalism.REAL.muG (epsSH D.R)) with hJ
  have hJc : ((cd : ℝ) * J : ℂ) = (‖v‖ ^ 4 / A.deg : ℝ) := by
    have hin : (⟪v, v⟫_ℂ : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have hint : ∫ g, coefOn (fun g => A.σ (P⁻¹ * g * P)) v v g * star (coefOn (fun g => A.σ (P⁻¹ * g * P)) v v g)
        ∂(Formalism.REAL.muG (epsSH D.R)) = ((J : ℝ) : ℂ) := by
      rw [hJ, ← integral_complex_ofReal]
      congr 1
      funext g
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [integral_smul_measure, hint, hin, ENNReal.coe_toReal, Complex.real_smul] at h2
    rw [h2]
    push_cast
    ring
  have hJr : (cd : ℝ) * J = ‖v‖ ^ 4 / A.deg := by exact_mod_cast hJc
  have hIv := hI P hP (fun x => ‖⟪v, A.σ (Matrix.of x) v⟫_ℂ‖ ^ 2)
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hdeg := hF.1
  unfold PI.BesselPeriodGGP.fdegH
  rw [hIv]
  change A.deg = c.toReal / cd * (‖v‖ ^ 4 / (c.toReal * J))
  have hJ' : J = ‖v‖ ^ 4 / A.deg / cd := by
    rw [← hJr]; field_simp
  rw [hJ']
  field_simp
end GlobalTheory.DegreeTie
