-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_PBH_embG_inv__e606f481920e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:14:25.445327+00:00
-- url     : https://prove2.me/submissions/9274eea4-14db-4b45-89a4-6e2635fbccc7

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_4d.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_embG_mul
import Theorems.hex_c4.hex_c9.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_one
import Theorems.hex_61.hex_46.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_one
import Theorems.hex_35.hex_9f.Thm_Formalism_FourierDecayAlt_P_Ux6_block3_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution {n ρ' : ℕ} (A : B.Mat k ρ') (hA : IsUnit A.det) : (U.embG k n ρ' A)⁻¹ = U.embG k n ρ' A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← embG_mul, Matrix.mul_nonsing_inv _ hA]
  rw [U.embG]; exact Ux3.block3_one
end Formalism.FourierDecayAlt.P.PBH
