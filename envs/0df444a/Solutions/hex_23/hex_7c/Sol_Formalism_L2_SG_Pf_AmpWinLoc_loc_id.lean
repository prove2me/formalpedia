-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AmpWinLoc.loc_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:23:40.065052+00:00
-- url     : https://prove2.me/submissions/6d7b39e1-8dac-44d4-8511-b40940781b40

import Mathlib
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Theorems.hex_c5.hex_fc.Thm_Formalism_L2_SG_Pf_AmpWinLoc_eT_emb
import Theorems.hex_88.hex_8f.Thm_Formalism_L2_SG_Pf_AmpWinLoc_eT_mul
import Theorems.hex_f8.hex_7d.Thm_Formalism_L2_SG_Pf_AmpWinLoc_uh_sub_range
import Theorems.hex_8c.hex_6e.Thm_Formalism_L2_SG_Pf_AmpWinLoc_muNB_haarB
import Theorems.hex_37.hex_34.Thm_Formalism_L2_SG_Pf_AmpWinLoc_map_mulMap
import Theorems.hex_99.hex_d8.Thm_Formalism_L2_SG_Pf_AmpWinLoc_invOn_mulMap
import Theorems.hex_d9.hex_53.Thm_Formalism_FourierDecayAlt_P_B2x9_nu_conc
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_62.hex_8d.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_nu_conc
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_6d.hex_c3.Thm_Formalism_L2_SG_Pf_BaseOf_muS_swap
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_SG_Pf_Choice_Tr_pos
import Theorems.hex_08.hex_03.Thm_Formalism_L2_SG_Pf_GoodS_nu_conc
import Theorems.hex_01.hex_52.Thm_Formalism_L2_SG_Pf_LocF_muS_haar
import Theorems.hex_67.hex_dd.Thm_Formalism_L2_SG_Pf_WuBL_theta_pos
import Theorems.hex_b8.hex_db.Thm_Formalism_L2_SG_Pf_WuBL_wT_at
import Theorems.hex_b0.hex_fd.Thm_Formalism_L2_SG_Pf_WuDec_Hloc_eq
import Theorems.hex_6e.hex_65.Thm_Formalism_L2_SG_Pf_WuDec_Hloc_sub
import Theorems.hex_3d.hex_f5.Thm_Formalism_L2_SG_Pf_WuDec_Nloc_sub
import Theorems.hex_a3.hex_4c.Thm_Formalism_L2_SG_Pf_WuDec_mul_mem_Sloc
import Theorems.hex_1f.hex_6f.Thm_Formalism_L2_SG_Pf_WuDec_norm_Wloc_inv
import Theorems.hex_e3.hex_94.Thm_Formalism_L2_SG_Pf_haarTr
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_45.hex_b8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_mul
import Theorems.hex_95.hex_e6.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_mul
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_d4.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_mul_46e16208f155
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_43.hex_70.Thm_PI_WUN_InA_mul
import Theorems.hex_7c.hex_0d.Thm_WlocSk_nu_conc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.QuantumDeterminants
  Formalism.L2.SG.Pf.Choice
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AmpWinLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.L2.SG.Pf.AmpWinLoc
theorem _root_.solution {β : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) → ℝ≥0∞} (hβm : Measurable β)
    (hβ1 : ∀ x, ∫⁻ s, β (s * x) ∂(QPK.mulMap (muNl C τ (vOf X τ)) (muHl C u τ (vOf X τ))) = 1) :
    ∫⁻ y, β y * ‖X.Wloc u (vOf X τ) y‖ₑ ^ 2 ∂(Formalism.REAL.muG (X.B.I.ε (vOf X τ))) = l2SG (C.nuS u τ) (wT C u τ) := by
  set e := eT C τ (vOf X τ) with he_def
  have he : MeasurableEmbedding e := eT_emb C τ (vOf X τ)
  have hθ := Formalism.L2.SG.Pf.WuBL.theta_pos C u τ
  obtain ⟨hz, hTz⟩ := Formalism.L2.SG.Pf.zTr C u τ
  have hT : 0 < Tz D.R.k D.R.rS (zB X (C.Qi τ) u τ) := by rw [hTz]; exact Tr_pos D u
  set g : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) → ℝ≥0∞ := fun y => β y * ‖X.Wloc u (vOf X τ) y‖ₑ ^ 2 with hg_def
  have hgm : Measurable g := hβm.mul ((X.Wloc_cont u (vOf X τ)).enorm.measurable.pow_const 2)
  set f : Mt D.R.k D.R.rS → ℝ≥0∞ := Function.extend e g 0 with hf_def
  have hfm : Measurable f := he.measurable_extend hgm measurable_const
  have hfe : ∀ γ, f (e γ) = g γ := fun γ => he.injective.extend_apply g 0 γ

  have h1 : ∫⁻ y, g y ∂(Formalism.REAL.muG (X.B.I.ε (vOf X τ))) = ∫⁻ x, f x ∂(muGB X (C.Q τ) (C.Qi τ) τ) := by
    have : muGB X (C.Q τ) (C.Qi τ) τ = (Formalism.REAL.muG (X.B.I.ε (vOf X τ))).map e := rfl
    rw [this, he.lintegral_map]
    exact lintegral_congr fun γ => (hfe γ).symm

  have h2 := C.nuS_q u τ f hfm

  have hconc := Formalism.L2.SG.Pf.GoodS.nu_conc hz hT (Formalism.L2.SG.Pf.haarTr C τ) (Formalism.L2.SG.Pf.LocF.muS_haar C u τ)
    (C.nuS_q u τ)
  have hae : ∀ᵐ x ∂(C.nuS u τ), Matrix.of x ∈ UH (Hpk D.R.k D.R.rS) := by
    rw [ae_iff]; exact hconc
  have hMS : Formalism.MainNotions.S.muS (C.muW u τ) (muNB D θ) = (QPK.mulMap (muNl C τ (vOf X τ)) (muHl C u τ (vOf X τ))).map e := by
    rw [map_mulMap C u τ]
    exact (Formalism.L2.SG.Pf.BaseOf.muS_swap hz hT (C.muW_haar u τ) (muNB_haarB (D := D) hθ)).symm
  have hSc : ∀ᵐ σ ∂(QPK.mulMap (muNl C τ (vOf X τ)) (muHl C u τ (vOf X τ))),
      σ ∈ QPK.prodSet (Formalism.L2.SG.Pf.WuDec.Nloc X u (vOf X τ)) (Formalism.L2.SG.Pf.WuDec.Hfix X u (vOf X τ)) :=
    mem_ae_iff.mpr (invOn_mulMap C u τ).2.2.1
  have h3 : ∀ᵐ x ∂(C.nuS u τ), ∫⁻ s, f (fun i j => (Matrix.of s * Matrix.of x) i j) ∂(Formalism.MainNotions.S.muS (C.muW u τ) (muNB D θ)) =
      ‖wT C u τ (Matrix.of x)‖ₑ ^ 2 := by
    filter_upwards [hae] with x hx
    obtain ⟨γx, rfl⟩ := uh_sub_range C τ hx
    rw [hMS, he.lintegral_map]
    have hin : ∀ᵐ σ ∂(QPK.mulMap (muNl C τ (vOf X τ)) (muHl C u τ (vOf X τ))),
        f (fun i j => (Matrix.of (e σ) * Matrix.of (e γx)) i j) = β (σ * γx) * ‖X.Wloc u (vOf X τ) γx‖ₑ ^ 2 := by
      filter_upwards [hSc] with σ hσ
      have e1 : (fun i j => (Matrix.of (e σ) * Matrix.of (e γx)) i j : Mt D.R.k D.R.rS) = e (σ * γx) := by
        rw [he_def, eT_mul]; rfl
      rw [e1, hfe]
      obtain ⟨m, hm, h, hh, rfl⟩ := hσ
      have hh' : h ∈ Formalism.L2.SG.Pf.WuDec.Hloc X u (vOf X τ) := by rw [Formalism.L2.SG.Pf.WuDec.Hloc_eq]; exact hh
      have hs : m * h ∈ Formalism.L2.SG.Pf.WuDec.Sloc X u (vOf X τ) :=
        Formalism.L2.SG.Pf.WuDec.mul_mem_Sloc X u _ (Formalism.L2.SG.Pf.WuDec.Nloc_sub X u _ hm)
          (Formalism.L2.SG.Pf.WuDec.Hloc_sub X u _ hh')
      show β (m * h * γx) * ‖X.Wloc u (vOf X τ) (m * h * γx)‖ₑ ^ 2 = _
      rw [← enorm_norm (X.Wloc u (vOf X τ) (m * h * γx)), Formalism.L2.SG.Pf.WuDec.norm_Wloc_inv X u _ hs, enorm_norm]
    rw [lintegral_congr_ae hin, lintegral_mul_const _ (show Measurable (fun a => β (a * γx)) from hβm.comp (measurable_mul_const γx)), hβ1 γx, one_mul]
    have hw : wT C u τ (Matrix.of (e γx)) = X.Wloc u (vOf X τ) γx := Formalism.L2.SG.Pf.WuBL.wT_at C u τ γx
    rw [hw]
  rw [h1, h2, lintegral_congr_ae h3]
  unfold l2SG
  rfl
end Formalism.L2.SG.Pf.AmpWinLoc
