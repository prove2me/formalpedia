-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_one_param_284cd2d4902d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:10:35.816315+00:00
-- url     : https://prove2.me/submissions/836f79e5-cba5-464f-be8b-89dac1b01027

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_c2.hex_de.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Jets__IsPermissibleOfCentre_4e7783df260ef758
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExp
import Definitions.hex_fa.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFinite
import Definitions.hex_5c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviSubmoduleDense
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_56.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsIsotypicSum
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
import Definitions.hex_0e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RpowNegLeOfDichotomy
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Definitions.hex_49.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitaryIwasawaLeviOne
import Definitions.hex_9c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SecondCountableGrp
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_fa.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditive
import Definitions.hex_5b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsBasisLieOfOrthogonal
import Definitions.hex_91.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SumSquaresComm
import Definitions.hex_1c.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WordBoundOfDelta
import Definitions.hex_54.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticOnUJOfWordBound
import Definitions.hex_67.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IterateRealSmul
import Definitions.hex_6b.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdmissibleOfIwasawaDecomposition
import Theorems.hex_44.hex_64.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_OneParam_analytic_coeff_d631f48c2897


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA
theorem _root_.solution : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G) (hU : IsURepOn G π) {v : H} (hs : IsSmoothVec G π v) (hw : WordBound G π v) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) (w : H), AnalyticOnNhd ℝ (fun t : ℝ => ⟪w, π (NormedSpace.exp (t • X)) v⟫_ℂ) Set.univ :=
  @GlobalTheory.CompanionTheory.Hypotheses₂.HCA.OneParam.analytic_coeff
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA
