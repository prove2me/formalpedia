-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.ms_iH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:45.678812+00:00
-- url     : https://prove2.me/submissions/52472e62-b6b6-45f3-bc97-e10c2f5c2e4e

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_54.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_conjT
import Theorems.hex_09.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_inv
import Theorems.hex_4d.hex_91.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_of
import Theorems.hex_53.hex_36.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_det_ne_of_gPoly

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
theorem _root_.solution : MS (fun Z : G.Mat (r + 1) => ((Matrix.of Z)⁻¹)ᴴ) Z0 := ms_conjT (ms_inv (ms_of Z0) (det_ne_of_gPoly T T' hT hT' hU))
end Formalism.FourierDecayAlt.P.PBI.Sm
