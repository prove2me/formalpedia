-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.uMap_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:40.921489+00:00
-- url     : https://prove2.me/submissions/3bb3bc7d-3163-4ef7-a24b-4f15d9fbc7d0

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Theorems.hex_aa.hex_84.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_uMap_mul
import Theorems.hex_14.hex_90.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_uMap_mul
import Theorems.hex_6e.hex_e0.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_uMap_one
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {n : B.Mat k r} (hn : n ∈ Nset k r) :
    C2.uMap k r z n⁻¹ = (C2.uMap k r z n)⁻¹ := by
  have hN := Formalism.FourierDecayAlt.P.unipotent_radical_closed k r
  have h1 : C2.uMap k r z n⁻¹ * C2.uMap k r z n = 1 := by
    rw [← uMap_mul hz (hN.inv_mem n hn) hn, Matrix.nonsing_inv_mul _ (hN.unit n hn)]
    exact Formalism.FourierDecayAlt.P.Dx2.Rad.uMap_one z hz
  exact (Matrix.inv_eq_left_inv h1).symm
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
