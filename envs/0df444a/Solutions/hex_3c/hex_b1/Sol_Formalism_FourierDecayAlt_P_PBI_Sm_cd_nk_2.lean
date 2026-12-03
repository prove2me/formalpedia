-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_nk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:44.595821+00:00
-- url     : https://prove2.me/submissions/8e099a5c-d0fa-4601-894f-d6c91d038ad0

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_1c.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_normSq
import Theorems.hex_70.hex_5e.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_kap
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ)
variable (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T') (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => nk (Matrix.of Z)) Z0 := by
  unfold nk
  exact ContDiffAt.sum fun b _ => cd_normSq (cd_kap T T' Z0 hT hT' hU b)
end Formalism.FourierDecayAlt.P.PBI.Sm
