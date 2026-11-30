-- Prove2me | solution 1 for GlobalTheory.RectBlockVolume.volM_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:01:54.795655+00:00
-- url     : https://prove2.me/submissions/04bbaa86-b67b-43ad-affa-b8f9410d5192

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_03.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProd
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBox
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMeasureTopBlockIntegralGLMaxIdeal
import Theorems.hex_16.hex_bb.Thm_GlobalTheory_RectBlockVolume_pi_smul_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.IndefR.Datum
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RectBlockVolume
open ValuativeRel
variable {k : Type} [MeasurableSpace k]
namespace GlobalTheory.RectBlockVolume
theorem _root_.solution (ν : Measure k) [SigmaFinite ν] (c : ℝ≥0) (m n : Type) [Fintype m] [Fintype n] :
    GlobalTheory.SplitWeil.volM ((c : ℝ≥0∞) • ν) m n =
      ((c : ℝ≥0∞) ^ (Fintype.card n * Fintype.card m)) • GlobalTheory.SplitWeil.volM ν m n := by
  unfold GlobalTheory.SplitWeil.volM
  rw [pi_smul_const n ν c]
  have e : ((c : ℝ≥0∞) ^ Fintype.card n) = ((c ^ Fintype.card n : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  rw [e, pi_smul_const m _ (c ^ Fintype.card n)]
  push_cast
  rw [← pow_mul]
  rfl
end GlobalTheory.RectBlockVolume
