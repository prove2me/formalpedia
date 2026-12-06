-- Prove2me | solution 1 for GlobalTheory.LatticeGerm.np_integral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:08:35.121025+00:00
-- url     : https://prove2.me/submissions/cc3a450e-7656-44b4-ba5f-df72ee48ee0f

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_6d.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateBound
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_2c.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStep
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivity
import Theorems.hex_39.hex_34.Thm_Formalism_FourierDecayAlt_P_GermRealisation_ae_ne_zero
import Theorems.hex_55.hex_e8.Thm_Formalism_FourierDecayAlt_P_PBASM_waveG_zero_eq_self
import Theorems.hex_f6.hex_94.Thm_Formalism_FourierDecayAlt_P_PBL_rr_eq_form
import Theorems.hex_bd.hex_3c.Thm_Formalism_FourierDecayAlt_P_PBO_pStdCpt_of_heads
import Theorems.hex_bd.hex_76.Thm_Formalism_FourierDecayAlt_P_head_top
import Theorems.hex_a0.hex_07.Thm_Formalism_FourierDecayAlt_P_radial_head
import Theorems.hex_9f.hex_ac.Thm_GlobalTheory_LatticeGerm_nPt_eq_nHead
import Theorems.hex_d1.hex_05.Thm_GlobalTheory_LatticeGerm_np_succ_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LatticeGerm
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem solution (hA : P5.ThmPActualCpt) (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ)
    {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : KB.CptCoef p.T.base F) {Cb : ℝ}
    (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (j : ℕ) (hj : j ≤ P.r) (w : List C.Letter)
    (hw : KB.CutWord P p.l0 w) (a a' : C.LPt) (ha : D.IsLocPt a j) (ha' : D.IsLocPt a' j) :
    Integrable (fun c : ℂ => TBB.NP p nn F (j + 1) w (a ++ [(1, c)]) (a' ++ [(1, c)])) ∧
      ∫ c : ℂ, TBB.NP p nn F (j + 1) w (a ++ [(1, c)]) (a' ++ [(1, c)]) = TBB.NP p nn F j w a a' := by
  obtain ⟨φ, -, hφi, hφ, hφs⟩ := PBO.pStdCpt_of_heads hA radial_head head_top Wp Wq P p F j hj w
    a a' ha ha' Cb hCb hF hw
  have hae : (fun c : ℂ => TBB.NP p nn F (j + 1) w (a ++ [(1, c)]) (a' ++ [(1, c)])) =ᵐ[volume]
      fun c => ((√(nHead P.k P.r a) * √(nHead P.k P.r a') / TBB.normC nn w : ℝ) : ℂ) * φ c := by
    filter_upwards [GermRealisation.ae_ne_zero] with c hc
    rw [np_succ_eq p nn F j hj w a a' ha.2 ha'.2, hφ c hc]
  refine ⟨(hφi.const_mul _).congr hae.symm, ?_⟩
  have h0 := hφs 0
  simp only [P5.fsv, zero_mul, map_zero, sub_zero, Complex.exp_zero, one_mul, PBASM.waveG_zero_eq_self] at h0
  rw [integral_congr_ae hae, integral_const_mul, h0, ← PBL.rr_eq_form p F j hj w a a' ha ha']
  unfold TBB.NP
  rw [nPt_eq_nHead _ _ _ a (by rw [ha.2]; exact hj), nPt_eq_nHead _ _ _ a' (by rw [ha'.2]; exact hj)]
