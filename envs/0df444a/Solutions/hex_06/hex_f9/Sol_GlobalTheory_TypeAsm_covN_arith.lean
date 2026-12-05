-- Prove2me | solution 1 for GlobalTheory.TypeAsm.covN_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:54:03.311803+00:00
-- url     : https://prove2.me/submissions/c9533c16-e1ea-494f-86b8-e7bf7a470b1d

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_b2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeReferenceLatticeStabiliserBoundsStatement
import Definitions.hex_c3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMapStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProofStatement
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_4a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairInnerLatticesUnimodularPrimitiveStatement
import Definitions.hex_45.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseNormalFormRealFramesAtRealPlacesStatement
import Definitions.hex_0c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointsBaseLatticeStabilizerFixedFrameUnipoteStatement
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModelsStatement
import Definitions.hex_c4.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealIntegralUnipotentBesselModelsCountableSubgroStatement
import Definitions.hex_0c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureEqOfStrictFundamentalSetsPlacewiseStatement
import Definitions.hex_3b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentCovolumeFiniteBounded
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TypeAsm
theorem _root_.solution (v : ℝ) (hv : 1 ≤ v) (r k f : ℕ) :
    1 ≤ ((2 * v) ^ (-((r : ℝ) * k)) * 1 * 2 ^ (r * (k + 1) + r * (r - 1))) ^ f * v ^ (k * r * f) := by
  have hv0 : 0 < v := by linarith
  have h2v : 0 < 2 * v := by linarith
  have hA : (2 * v) ^ (-((r : ℝ) * k)) * v ^ (k * r) = ((2 : ℝ) ^ (r * k))⁻¹ := by
    rw [Real.rpow_neg h2v.le, show ((r : ℝ) * k) = ((r * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow,
      show k * r = r * k from Nat.mul_comm k r]
    have : (0 : ℝ) < v ^ (r * k) := pow_pos hv0 _
    field_simp
  have hB : ((2 * v) ^ (-((r : ℝ) * k)) * 1 * 2 ^ (r * (k + 1) + r * (r - 1))) ^ f * v ^ (k * r * f) =
      (((2 : ℝ) ^ (r * k))⁻¹ * 2 ^ (r * (k + 1) + r * (r - 1))) ^ f := by
    rw [← hA, pow_mul, ← mul_pow]
    ring
  rw [hB]
  apply one_le_pow₀
  rw [← div_eq_inv_mul, one_le_div (by positivity)]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [Nat.zero_le (r * (r - 1))]
end GlobalTheory.TypeAsm
