-- Prove2me | Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentGramNullAndFibreVolumeNormalForm
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentGramNullAndFibreVolumeNormalForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:55:47.625553+00:00
-- url     : https://prove2.me/theorems/85c5f51c-004f-5392-aaed-a737bcf41483
-- title:
--   Flag Unipotent Gram Null And Fibre Volume Normal Form
-- statement:
--   Definitions and structural lemmas for Flag Unipotent Gram Null And Fibre Volume Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagUnipotentGramNullAndFibreVolumeNormalForm.lean

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_3a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelHeightBoundSectionStatement
import Definitions.hex_b3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramEqGramDetProjectionNormalFormStatement
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_13.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoSidedSizeFunctionPosInvariantContinuous
import Definitions.hex_c2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagUnipotentEqStabilizerTimesSectionStatement
import Definitions.hex_43.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulVec
import Definitions.hex_b3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoMulPiPowLeFourPow
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberNormalizedInvariance
import Definitions.hex_59.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagGramNumberNormalizedIndicatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.FibreNormal
def lowEquiv {r j : ℕ} (hj : j ≤ r) : Fin j ≃ {a : Fin r // a.val < j} where
  toFun b := ⟨Fin.castLE hj b, b.2⟩
  invFun a := ⟨a.1.val, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end GlobalTheory.Amp.FibreNormal


