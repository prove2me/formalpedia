-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceLastLevel.adR_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T20:47:03.8968+00:00
-- url     : https://prove2.me/submissions/41e54396-5bbc-4e97-9e5b-904fdb40ae11

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Theorems.hex_f1.hex_b6.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_gN_mul_le
import Theorems.hex_95.hex_e9.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_norm_le_gN
import Theorems.hex_bb.hex_65.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_gN_inv_GV
import Theorems.hex_b1.hex_9f.Thm_Formalism_FourierDecayAlt_P_B6_gN_mul_le
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_c4.hex_45.Thm_Formalism_FourierDecayAlt_P_Ux10_Lt_unit
import Theorems.hex_f5.hex_0e.Thm_Formalism_FourierDecayAlt_P_Ux5_gN_le_of_EB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceLastLevel
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.SliceLastLevel
theorem _root_.solution {n' : B.Mat k r} (hn' : n' ∈ B.GV k r) (i : Formalism.FourierDecayAlt.P.Ux10.J k r) :
    ‖adR n' i‖ ≤ ((2 * r + k + 1 : ℕ) : ℝ) * B.gN n' ^ 2 := by
  have hEB : Formalism.FourierDecayAlt.P.Ux5.EB (Formalism.FourierDecayAlt.P.Ux10.Lt i) 1 := fun a b => (Formalism.FourierDecayAlt.P.Ux10.Lt_unit i).2 a b
  have h1 := norm_le_gN (adR n' i)
  have h2 := gN_mul_le (n'⁻¹ * Formalism.FourierDecayAlt.P.Ux10.Lt i) n'
  have h3 := gN_mul_le n'⁻¹ (Formalism.FourierDecayAlt.P.Ux10.Lt i)
  have h4 : B.gN (Formalism.FourierDecayAlt.P.Ux10.Lt i) ≤ ((2 * r + k + 1 : ℕ) : ℝ) * 1 :=
    Formalism.FourierDecayAlt.P.Ux5.gN_le_of_EB _ hEB zero_le_one
  rw [gN_inv_GV hn'] at h3
  have hn0 : 0 ≤ B.gN n' := le_trans zero_le_one (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gN_ge_one hn')
  calc ‖adR n' i‖ ≤ B.gN (n'⁻¹ * Formalism.FourierDecayAlt.P.Ux10.Lt i) * B.gN n' := h1.trans h2
    _ ≤ (B.gN n' * B.gN (Formalism.FourierDecayAlt.P.Ux10.Lt i)) * B.gN n' := by gcongr
    _ ≤ (B.gN n' * (((2 * r + k + 1 : ℕ) : ℝ) * 1)) * B.gN n' := by gcongr
    _ = ((2 * r + k + 1 : ℕ) : ℝ) * B.gN n' ^ 2 := by ring
end Formalism.FourierDecayAlt.P.SliceLastLevel
