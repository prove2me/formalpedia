-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.HM.pW_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:59:00.828718+00:00
-- url     : https://prove2.me/submissions/5eff6114-af2c-419e-84b2-e91c3f383496

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_a9.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasHM
import Theorems.hex_68.hex_22.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_add
import Theorems.hex_84.hex_eb.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_prW_smul
import Theorems.hex_60.hex_63.Thm_Formalism_FourierDecayAlt_P_PBM_prW_smul
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM Formalism.FourierDecayAlt.P.CutBP.TNM.HM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.FourierDecayAlt.P5.HerB
noncomputable section
variable {k r : ℕ}
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutBP.TNM.HM
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) : Continuous (pW k r z) := by
  let L : (Fin (2 * r + k + 1) → ℂ) →ₗ[ℂ] (Fin (2 * r + k + 1) → ℂ) :=
    { toFun := pW k r z
      map_add' := fun v w => Formalism.FourierDecayAlt.P.Dx2.DF.prW_add z v w
      map_smul' := fun c v => Formalism.FourierDecayAlt.P.Dx2.DF.prW_smul z v c }
  exact L.continuous_of_finiteDimensional
end Formalism.FourierDecayAlt.P.CutBP.TNM.HM
