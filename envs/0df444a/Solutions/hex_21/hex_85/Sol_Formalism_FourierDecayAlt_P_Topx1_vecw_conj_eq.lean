-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:49:58.445952+00:00
-- url     : https://prove2.me/submissions/64f76dd2-560f-481c-9400-b0cf115bfb94

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_7d.hex_4d.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_hpart1_conj
import Theorems.hex_98.hex_15.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_hpart2_conj
import Theorems.hex_fe.hex_63.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_unitB_conj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_conj
import Theorems.hex_63.hex_35.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hpart1_conj
import Theorems.hex_90.hex_36.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hpart2_conj
import Theorems.hex_fb.hex_23.Thm_Formalism_FourierDecayAlt_Q_TInvW_hpart1_conj
import Theorems.hex_f7.hex_49.Thm_Formalism_FourierDecayAlt_Q_TInvW_hpart2_conj
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_7c.hex_65.Thm_PI_QnHermHaar_HermitianAdjointLemmas_hpart1_conj
import Theorems.hex_2e.hex_b4.Thm_PI_QnHermHaar_HermitianAdjointLemmas_hpart2_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {m₀ : B.Mat k r} (hmU : m₀ ∈ UH (Hpk k r)) (um : IsUnit m₀.det) {m : ℕ}
    (Bs' : Fin m → Fin (2 * r + k + 1) → ℂ) (a b : Fin m) :
    Q.unitB (Hpk k r) (fun a => m₀ *ᵥ Bs' a) a b = m₀ * Q.unitB (Hpk k r) Bs' a b * m₀⁻¹ ∧
    hpart1 (Hpk k r) (m₀ * Q.unitB (Hpk k r) Bs' a b * m₀⁻¹) = m₀ * hpart1 (Hpk k r) (Q.unitB (Hpk k r) Bs' a b) * m₀⁻¹ ∧
    hpart2 (Hpk k r) (m₀ * Q.unitB (Hpk k r) Bs' a b * m₀⁻¹) = m₀ * hpart2 (Hpk k r) (Q.unitB (Hpk k r) Bs' a b) * m₀⁻¹ := by
  have hiU := WeylGroupFacts.uh_inv hmU
  have hii : (m₀⁻¹)⁻¹ = m₀ := Matrix.nonsing_inv_nonsing_inv _ um
  have e1 := LeftDerivativeCurves.unitB_conj hiU Bs' a b
  have e2 := LeftDerivativeCurves.hpart1_conj hiU (Q.unitB (Hpk k r) Bs' a b)
  have e3 := LeftDerivativeCurves.hpart2_conj hiU (Q.unitB (Hpk k r) Bs' a b)
  rw [hii] at e1 e2 e3
  exact ⟨e1, e2, e3⟩
end Formalism.FourierDecayAlt.P.Topx1
