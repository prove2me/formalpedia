-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.fix_supXs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:08:33.4842+00:00
-- url     : https://prove2.me/submissions/a18b8d53-0f09-4d44-8a73-9f89dc097574

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Theorems.hex_d6.hex_ef.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_sum_es

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
theorem _root_.solution {h : B.Mat k r} (hms : ∀ a : Fin r, h *ᵥ es k r a = es k r a) {x : Fin (2 * r + k + 1) → ℂ}
    (hx : ∀ i : Fin (2 * r + k + 1), i.val ≤ r + k → x i = 0) : h *ᵥ x = x := by
  rw [sum_es x hx, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hms]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
