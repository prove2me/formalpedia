-- Prove2me | solution 1 for GlobalTheory.JetBoundEqualTypesReg.of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:38:38.020647+00:00
-- url     : https://prove2.me/submissions/acd2c16d-08f5-41e2-87b0-9d353eb99b79

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_5a.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqDecay
import Definitions.hex_7a.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqShift
import Definitions.hex_f1.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormaliserAcrossPlaces
import Definitions.hex_f4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BigCellJetBoundShiftedTypePlace
import Definitions.hex_1d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroLimitOfXiExists
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetBoundEqualTypesThreePlacesOfXiIntegrable
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_a9.hex_58.Thm_Formalism_FourierDecayAlt_P_CutBP2_normaliser_across_places
import Theorems.hex_de.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutBPEq_ckOn_fpmSh
import Theorems.hex_3d.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutBPEq_ckOn_of_polyOp
import Theorems.hex_0e.hex_68.Thm_Formalism_FourierDecayAlt_P_CutBPEq_shifted_decay
import Theorems.hex_ed.hex_f2.Thm_Formalism_FourierDecayAlt_P_CutBPEq_ttp_eq
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_HCXi_LeOne_base
import Theorems.hex_26.hex_79.Thm_GlobalTheory_JetBoundShifted_main
import Theorems.hex_83.hex_51.Thm_GlobalTheory_JetConstSq_main
import Theorems.hex_3c.hex_f1.Thm_GlobalTheory_PointwiseBoundDecay_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.JetBoundEqualTypesReg
namespace GlobalTheory.JetBoundEqualTypesReg
theorem _root_.solution : P5.ThmPActualCpt → ∀ Cb C₃ CΛ C₀ : ℝ, 0 ≤ C₃ → 0 ≤ CΛ → 0 ≤ C₀ → ∃ C₄ Cc : ℝ, ∀ (P : M.Par) (Wp Wq Wqp Wqm : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [NormedAddCommGroup Wqp] [InnerProductSpace ℂ Wqp] [FiniteDimensional ℂ Wqp] [NormedAddCommGroup Wqm] [InnerProductSpace ℂ Wqm] [FiniteDimensional ℂ Wqm] (up up' um um' : ℕ → ℝ) (p : KB.Pl P Wp Wq) (pp : KB.Pl (shP P up up') Wp Wqp) (pm : KB.Pl (shP P um um') Wp Wqm) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Ap : B.Mat P.k P.r → (Wqp →L[ℂ] Wq)) (Am : B.Mat P.k P.r → (Wqm →L[ℂ] Wq)) (ApPt : C.LPt → (Wqp →L[ℂ] Wq)) (AmPt : C.LPt → (Wqm →L[ℂ] Wq)) (b Λ A₀ : ℝ) (n₀ p₀ d : ℕ) (χ nnp nnm : ℝ → ℝ) (Yp Ym : Finset ℝ) (K N : ℕ), 3 ≤ b → 1 ≤ Λ → Λ ≤ b ^ (CΛ * ((2 * P.r + 2 : ℕ) : ℝ)) → n₀ ≤ 30 * (P.r + 1) ^ 2 + 6 → (p₀ : ℝ) ≤ C₀ * ((P.r : ℝ) + 1) ^ 2 → pp.T.base.z = p.T.base.z → pp.T.base.z' = p.T.base.z' → pm.T.base.z = p.T.base.z → pm.T.base.z' = p.T.base.z' → 3 ≤ K → (P.r + 1) * K ≤ N → C6.IsCut0 χ → (∀ y, 0 < nnp y) → (∀ y, 0 < nnm y) → KB.InDDplus2 (shP P up up') pp.l0 pp.T.base Cb pp.Θ → KB.InDDplus2 (shP P um um') pm.l0 pm.T.base Cb pm.Θ → B.CkOn ⊤ (B.GV P.k P.r) f → (∀ m : ℕ, B.InCC A₀ m f) → CutBPEq.PolyOp d Ap → CutBPEq.PolyOp d Am → Cc * ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A₀ - (((2 * P.r + 2) * p₀ : ℕ) : ℝ) - d → AmapsSh p pp pm f Ap Am ApPt AmPt b n₀ → TBB.RegularityBoundBigCell p f b C₃ (2 * p₀ + n₀) → TBBx5.WaveGrid pp nnp Yp Λ K N → TBBx5.LiftGrid pp nnp Yp Λ K N → TBBx5.WaveGrid pm nnm Ym Λ K N → TBBx5.LiftGrid pm nnm Ym Λ K N → (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, TBB.BlockGrowthBound pp nnp (apx (D.cutF pp.T.base χ (fpmSh pp f Ap p₀) ε) n) Yp K N) → (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, TBB.BlockGrowthBound pm nnm (apx (D.cutF pm.T.base χ (fpmSh pm f Am p₀) ε) n) Ym K N) → LimEvT pp χ (fpmSh pp f Ap p₀) Yp N → LimEvT pm χ (fpmSh pm f Am p₀) Ym N → LimBd pp nnp (fpmSh pp f Ap p₀) Yp N → LimBd pm nnm (fpmSh pm f Am p₀) Ym N → TBB.ThmBpAt p f b C₄ n₀ p₀ := by
  intro hA Cb C₃ CΛ C₀ hC₃ hCΛ hC₀
  obtain ⟨C₂, Cc, hC₂, hPt⟩ := GlobalTheory.PointwiseBoundDecay.main hA Cb
  obtain ⟨C₄, hC₄⟩ := GlobalTheory.JetBoundShifted.main C₃ CΛ C₀ C₂ hC₃ hCΛ hC₀ hC₂
  refine ⟨C₄, Cc, ?_⟩
  intro P Wp Wq Wqp Wqm _ _ _ _ _ _ _ _ _ _ _ _ up up' um um' p pp pm f Ap Am ApPt AmPt b Λ A₀ n₀ p₀ d χ nnp nnm
    Yp Ym K N hb hΛ hΛb hn₀ hp₀ hzp hzp' hzm hzm' hK hKN hχ hnnp hnnm hDDp hDDm hf hfA hAp hAm hth
    hAms hReg hWGp hLGp hWGm hLGm hI5p hI5m hDp hDm hBdp hBdm
  have hNorm := normaliser_across_places P Wp Wq Wqp Wqm up up' um um' p pp pm f Ap Am ApPt AmPt b n₀ p₀
    hzp hzp' hzm hzm' hAms
  have hdp := shifted_decay P Wp Wq Wqp up up' pp f Ap A₀ d p₀ hfA hAp
  have hdm := shifted_decay P Wp Wq Wqm um um' pm f Am A₀ d p₀ hfA hAm
  have hPp := hPt Wp Wqp (shP P up up') pp (fpmSh pp f Ap p₀) Λ _ χ nnp Yp K N hΛ hK hKN hχ hnnp hDDp
    (ckOn_fpmSh pp p₀ hf (ckOn_of_polyOp hAp)) hdp hth hWGp hLGp hI5p hDp hBdp
  have hPm := hPt Wp Wqm (shP P um um') pm (fpmSh pm f Am p₀) Λ _ χ nnm Ym K N hΛ hK hKN hχ hnnm hDDm
    (ckOn_fpmSh pm p₀ hf (ckOn_of_polyOp hAm)) hdm hth hWGm hLGm hI5m hDm hBdm
  exact hC₄ P Wp Wq Wqp Wqm up up' um um' p pp pm f _ _ b Λ n₀ p₀ hb hΛ hΛb hn₀ hp₀
    (ttp_eq p pp hzp hzp') (ttp_eq p pm hzm hzm') hNorm hPp hPm hReg
end GlobalTheory.JetBoundEqualTypesReg
