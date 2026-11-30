-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.dZ_dZb_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:11:54.645294+00:00
-- url     : https://prove2.me/submissions/b0a7d05d-d7a4-43b5-986b-afe3aa064bb1

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution {F : ℂ → ℂ} {w α β : ℂ} (h : ∀ v, fderiv ℝ F w v = α * v + β * star v) :
    dZ F w = α ∧ dZb F w = β := by
  have h1 := h 1
  have hI := h Complex.I
  simp only [star_one, mul_one, Complex.star_def, Complex.conj_I] at h1 hI
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · simp only [dZ, h1, hI]
    linear_combination (-(1 / 2 : ℂ) * α + (1 / 2 : ℂ) * β) * hII
  · simp only [dZb, h1, hI]
    linear_combination ((1 / 2 : ℂ) * α - (1 / 2 : ℂ) * β) * hII
end Formalism.FourierDecayAlt.P.NFx4
