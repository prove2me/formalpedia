-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA4_4_8I2PairMassTerm_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T15:27:18.461203+00:00
-- url     : https://prove2.me/submissions/500e3078-1907-4313-9f92-47e71fdb91a0

import Mathlib
import Definitions.hex_2d.hex_1a.Def_OAIQ254M009
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_65.hex_51.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA4_4_8I2PairMassTermLog_sound
import Theorems.hex_cb.hex_be.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA4_4_8I2PairMass_sound
import Theorems.hex_a5.hex_73.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_entropyTerm_ball

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA4_4_8I2Pair
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators
lemma CA4_4_8I2PairMassTerm_sound_oai : CA4_4_8I2PairMassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA4_4_8I2PairValue a))) := by
  exact contains_sound (entropyTerm_ball (CA4_4_8I2PairMass_sound) CA4_4_8I2PairMassTermLog_sound) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA4_4_8I2PairMassTerm_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA4_4_8I2PairMassTerm_sound_oai
