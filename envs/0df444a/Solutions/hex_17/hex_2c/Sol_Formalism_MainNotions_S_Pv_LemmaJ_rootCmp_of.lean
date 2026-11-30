-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.LemmaJ.rootCmp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:56:52.348328+00:00
-- url     : https://prove2.me/submissions/25a2e5fc-fab0-4d66-8adb-b539adda0dc4

import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
import Theorems.hex_62.hex_41.Thm_Formalism_MainNotions_S_Pv_LemmaJ_conj_conj_id
import Theorems.hex_f8.hex_12.Thm_Formalism_MainNotions_S_Pv_LemmaJ_measurable_conjL
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.MainNotions.S.Pv.LemmaJ
theorem _root_.solution (hCR : CellRep) (hTr : AmpTransport) (hRJ : RootJac) (hRH : RootHaar) (hOQ : OrbQuotEx)
    (hRA : RelAtPt) : RootCmp := by
  intro D τ w w' θ W hW lam' A hA hT hT' γ p hrel θ' hθ' νR hRM
  have hz : inWb D.R.k D.R.rS W.z := hW.2.2.1
  have hz' : inWb D.R.k D.R.rS W.z' := hW.2.2.2.1
  have hTz : Tz D.R.k D.R.rS W.z = Tr D w := hW.2.2.2.2.1
  have hTz' : Tz D.R.k D.R.rS W.z' = Tr D w' := hW.2.2.2.2.2.1
  obtain ⟨n, hn, n', hn', g₀, hγ, hg₀, hZ, hG, hMon, μ₀, hnull, hmap, hquot⟩ :=
    hCR D W γ p θ' νR hz hz' (hTz ▸ hT) (hTz' ▸ hT') hrel hRM
  have hka : 0 < D.host.ka := by
    unfold Formalism.BasicNotions.Host.ka Formalism.BasicNotions.Host.v Formalism.BasicNotions.Host.rdE
    apply div_pos Real.pi_pos
    apply half_pos
    apply Real.rpow_pos_of_pos
    exact abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero _))
  have hgpos : (0:ℝ) < (D.host.g 0 : ℝ) * (D.host.g 1 : ℝ) :=
    mul_pos (Nat.cast_pos.2 (D.host.g_prime 0).pos) (Nat.cast_pos.2 (D.host.g_prime 1).pos)
  have hcpos : 0 < 2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) := by positivity
  have hcnorm : ‖(toBessel D τ w w' θ W lam' A hW hA hT hT').c‖ = 2 * D.host.ka / gg D := by
    show ‖((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg hcpos.le]
    rfl
  have hc0 : (toBessel D τ w w' θ W lam' A hW hA hT hT').c ≠ 0 := by
    intro h
    have h2 := congrArg (fun c : ℂ => ‖c‖) h
    simp only [norm_zero] at h2
    rw [hcnorm] at h2
    unfold gg at h2
    linarith
  have hstar : star (toBessel D τ w w' θ W lam' A hW hA hT hT').c = (toBessel D τ w w' θ W lam' A hW hA hT hT').c := by
    show star (((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ)) = _
    rw [Complex.star_def]
    exact Complex.conj_ofReal _
  have hPt : IsPtRepO (toBessel D τ w w' θ W lam' A hW hA hT hT') p g₀ := ⟨hg₀, hZ⟩
  have hmap' : μ₀.map (rootCoords D.R.k D.R.rS (toBessel D τ w w' θ W lam' A hW hA hT hT').z' p) =
      ENNReal.ofReal ((‖(toBessel D τ w w' θ W lam' A hW hA hT hT').c‖ / (2 * Real.pi)) ^ (rootPat p).card) •
        volume := by
    rw [hcnorm]
    exact hmap
  have hRM' := hRJ D.R.k D.R.rS _ p g₀ μ₀ hPt hG hnull hmap'
  have hHaar := hRH D.R.k D.R.rS _ p g₀ μ₀ hc0 hPt hG hnull hmap'
  obtain ⟨ν, hν⟩ := hOQ D.R.k D.R.rS _ p g₀ _ hPt hG hHaar
  have hRel := hRA D.R.k D.R.rS _ p g₀ hstar hPt hG
  obtain ⟨hq0, hamp⟩ := hTr D τ w w' θ W hW lam' A hA hT hT' n n' g₀ hn hn' hg₀ θ' hθ' μ₀ νR hnull hquot
  refine ⟨g₀, μ₀.map (fun x => fun i j => (g₀ * Matrix.of x * g₀⁻¹) i j),
    ENNReal.ofReal θ' • νR.map (fun x => fun i j => (n' * Matrix.of x) i j), ν,
    hPt, hG, hMon, hRel, hRM', hHaar, hν, ?_, ?_⟩
  · have hid : (fun x : Mt D.R.k D.R.rS => fun i j => (g₀⁻¹ * Matrix.of x * g₀) i j) ∘
        (fun x : Mt D.R.k D.R.rS => fun i j => (g₀ * Matrix.of x * g₀⁻¹) i j) = id :=
      conj_conj_id hg₀
    rw [Measure.map_map (measurable_conjL _ _) (measurable_conjL _ _), hid, Measure.map_id]
    exact hq0
  · rw [hγ]
    exact le_of_eq hamp
end Formalism.MainNotions.S.Pv.LemmaJ
