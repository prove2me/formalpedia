-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.CutMP.StepB.posL_cI_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:38:57.65088+00:00
-- url     : https://prove2.me/submissions/25e7daba-919c-4457-8542-c314b7d4affa

import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_c8.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepB
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped ContDiff
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)} (hD : IsOpen D)
theorem solution {t : ℕ} (a : Fin t → Fin (2 * r + k + 1)) : posL k r 0 ∘ (cI ∘ a) = a := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold posL; first | rfl | omega | ring | norm_num | simp_all | grind)
