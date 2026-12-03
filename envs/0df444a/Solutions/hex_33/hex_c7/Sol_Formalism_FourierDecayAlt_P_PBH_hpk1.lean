-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.hpk1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:56:24.175181+00:00
-- url     : https://prove2.me/submissions/e938ef7b-4555-4392-9bfe-a402f46b5c6c

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_d4.hex_12.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_apply
import Theorems.hex_2f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Ux2_hpkBlocks
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_9a.hex_b9.Thm_Formalism_FourierDecayAlt_P_Ux3_hpkBlocks
import Theorems.hex_b9.hex_27.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_apply
import Theorems.hex_1f.hex_6d.Thm_Formalism_FourierDecayAlt_P_Ux4_hpkBlocks
import Theorems.hex_cf.hex_90.Thm_Formalism_FourierDecayAlt_P_Ux6_block3_apply
import Theorems.hex_43.hex_c6.Thm_Formalism_FourierDecayAlt_P_Ux6_hpkBlocks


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
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (p q : U.Ix k 1 ρ) : Hpk k (1 + ρ) (U.eB k 1 ρ p) (U.eB k 1 ρ q) =
    Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (Hpk k ρ))
      (Matrix.fromRows (G.wMat 1) 0) (Matrix.fromCols (G.wMat 1) 0) 0 p q := by
  rw [Ux3.hpkBlocks k 1 ρ, Ux3.block3_apply]
end Formalism.FourierDecayAlt.P.PBH
