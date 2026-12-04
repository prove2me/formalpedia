-- Prove2me | solution 1 for GlobalTheory.Mem.PreXModel.win_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:45.86266+00:00
-- url     : https://prove2.me/submissions/fa818cdc-f1cd-4da8-968c-a9b9aad7af22

import Mathlib
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelevelCoprimeOfModOne
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModulusBbDisjoint
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNonnegOfImagQuadratic
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_ff.hex_cd.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_MuParallel
import Definitions.hex_4b.hex_03.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPreDataDyadicFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PreXModel
open Formalism.BasicNotions NumberField IsDedekindDomain
namespace GlobalTheory.Mem.PreXModel
theorem _root_.solution (T : ℝ) (hT : 0 < T) (n : ℝ) (hn : 0 < n) :
    (T ^ n * 4 / ((1 : ℕ) : ℝ)) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ (-(2 : ℝ) / n) = T := by
  have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
  rw [Nat.cast_one, div_one, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hT.le, h4,
    ← Real.rpow_mul (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
  have h1 : n * (1 / n) = 1 := by field_simp
  have h2 : 2 * (1 / n) + -2 / n = 0 := by ring
  rw [h1, h2, Real.rpow_one, Real.rpow_zero, mul_one]
end GlobalTheory.Mem.PreXModel
