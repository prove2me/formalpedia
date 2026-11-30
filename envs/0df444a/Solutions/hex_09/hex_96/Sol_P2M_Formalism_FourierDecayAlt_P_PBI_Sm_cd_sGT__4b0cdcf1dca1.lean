-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_PBI_Sm_cd_sGT__4b0cdcf1dca1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:19.636782+00:00
-- url     : https://prove2.me/submissions/792509a3-ea93-42b4-ad67-aeb8e3a1834b

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_cf.hex_f7.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_gPoly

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
theorem _root_.solution : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => sGT' T T' (Matrix.of Z)) Z0 := by
  unfold sGT'
  exact ((cd_gPoly T T' Z0 hT hT' hU).div_const T').sqrt (div_pos hU hT').ne'
end Formalism.FourierDecayAlt.P.PBI.Sm
