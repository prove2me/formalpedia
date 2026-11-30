-- Prove2me | Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeAbsolutelyConvergentOperatorNormLe
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeAbsolutelyConvergentOperatorNormLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:57:28.533447+00:00
-- url     : https://prove2.me/theorems/6c94b3c4-6057-5b60-b533-181f8107235d
-- title:
--   Amplitude Absolutely Convergent Operator Norm Le
-- statement:
--   Definitions and structural lemmas for Amplitude Absolutely Convergent Operator Norm Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeAbsolutelyConvergentOperatorNormLe.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_32.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselZhatInvAndRegularIffStatement
import Definitions.hex_8f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOperatorNormFinalArithmeticLeStatement
import Definitions.hex_66.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplificationAbsoluteSidePieceBoundStatement
import Definitions.hex_b7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBoundByDyadicSummationStatement
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousOnMajorantFlagLengthsStatement
import Definitions.hex_5d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivityStatement
import Definitions.hex_8a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPowStatement
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodularStatement
import Definitions.hex_cd.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableAndNormAmplitudeLeOfPairingsStatement
import Definitions.hex_e6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TopMinorAndGramNumberLeMajorantLengthsStatement
import Definitions.hex_0c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurableStatement
import Theorems.hex_1b.hex_93.Thm_GlobalTheory_Amp_OnePiece_continuous_lmul
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_SgInf_isUnit_det_of_mem_GG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.AbsConv
variable {k r : ℕ}
theorem continuous_lmul (a : Mat k r) : Continuous (lmulM a : Mt k r → Mt k r) :=
  continuous_const.matrix_mul (continuous_id (X := Mat k r))
theorem lmul_inv_lmul {γ : Mat k r} (hγ : γ ∈ GG k r) (x : Mt k r) : lmulM γ⁻¹ (lmulM γ x) = x :=
  Matrix.nonsing_inv_mul_cancel_left γ (Matrix.of x) (isUnit_det_of_mem_GG hγ)
def lmulEquiv {γ : Mat k r} (hγ : γ ∈ GG k r) : Mt k r ≃ᵐ Mt k r where
  toFun := lmulM γ
  invFun := lmulM γ⁻¹
  left_inv := lmul_inv_lmul hγ
  right_inv x := Matrix.mul_nonsing_inv_cancel_left γ (Matrix.of x) (isUnit_det_of_mem_GG hγ)
  measurable_toFun := (continuous_lmul γ).measurable
  measurable_invFun := (continuous_lmul γ⁻¹).measurable
def Gs (k r : ℕ) : Set (Mt k r) := {x | Matrix.of x ∈ GG k r}
def ext0 (f : Mat k r → ℝ) : Mt k r → ℝ := Set.indicator (Gs k r) fun x => f (Matrix.of x)
def Kc (k r : ℕ) (De : ℝ) : ℝ :=
  (4 * r : ℝ) ^ (11 * r ^ 2) * De ^ (12 * r ^ 2) * (Real.pi * Real.exp 1 / ((k - 2 - r : ℕ) : ℝ)) ^ (r * (k - 2 - r)) *
    4 ^ (k - 2 - r) * ((r + 1) * 4 ^ (24 * r ^ 3 + 1))
end GlobalTheory.Amp.AbsConv


