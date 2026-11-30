-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB2_1_5I1R10H_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T13:15:21.256506+00:00
-- url     : https://prove2.me/submissions/599b0dd1-4a9a-47bd-b06b-6a657f5d8a02

import Mathlib
import Definitions.hex_27.hex_8b.Def_OAIQ254M010
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_e5.hex_62.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_finSumBall_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_fa.hex_6e.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_1_5I1R10Raw_sound
import Theorems.hex_92.hex_b0.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_homogeneous_enclosed

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_CertificatesReplay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
namespace MatrixMultiplication.AllFieldCertificates

open MatrixMultiplication.Foundation.RationalLogCertificate

namespace Ball

theorem bounds {b : Ball} {x : ℝ} (h : b.Encloses x) :
    (b.lower : ℝ) ≤ x ∧ x ≤ (b.upper : ℝ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  simp only [lower, upper, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith

end Ball

end MatrixMultiplication.AllFieldCertificates

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SparseContraction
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
open AllFieldInitialEntropyCertificate
open scoped BigOperators

lemma entropyTerm_zero_ball {p : ℝ} (hp : (Ball.exact 0).Encloses p) :
    (Ball.exact 0).Encloses (Foundation.entropyTerm p) := by
  have hb := Ball.bounds hp
  have h : p = 0 := by norm_num [Ball.lower, Ball.upper, Ball.exact] at hb <;> linarith
  simp only [h, Foundation.entropyTerm, neg_zero, zero_mul]
  simpa only [Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators

lemma entropyFin_enclosed (n : ℕ) (p : Fin n → ℝ) (bs : Fin n → Ball)
    (h : ∀ i, (bs i).Encloses (Foundation.entropyTerm (p i))) :
    (finSumBall n bs).Encloses (Foundation.finiteEntropy p) :=
  finSumBall_sound n _ _ h

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityB_CapB2_1_5I1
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
lemma CB2_1_5I1R10Certificates_valid :
    CB2_1_5I1R10Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CB2_1_5I1R10P_check : ∀ a : Fin 6, contains (CB2_1_5I1R10Raw a) (CB2_1_5I1R10P a) = true := by
  decide +kernel
lemma CB2_1_5I1R10P_sound (a : Fin 6) :
    (CB2_1_5I1R10P a).Encloses (CB2_1_5I1R10Value a) :=
  contains_sound (CB2_1_5I1R10Raw_sound a) (CB2_1_5I1R10P_check a)
lemma CB2_1_5I1R10Terms_sound (a : Fin 6) :
    (CB2_1_5I1R10Terms a).Encloses (Foundation.entropyTerm (CB2_1_5I1R10Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CB2_1_5I1R10Certificates_valid
    (CB2_1_5I1R10CertificateIndex a) (CB2_1_5I1R10P_sound a)
lemma CB2_1_5I1R10Entropy_sound : CB2_1_5I1R10Entropy.Encloses (Foundation.finiteEntropy CB2_1_5I1R10Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB2_1_5I1R10Value CB2_1_5I1R10Terms CB2_1_5I1R10Terms_sound) (by decide +kernel)
lemma CB2_1_5I1R10Mass_sound : CB2_1_5I1R10Mass.Encloses (∑ a, CB2_1_5I1R10Value a) := by
  exact contains_sound (finSumBall_sound 6 CB2_1_5I1R10P CB2_1_5I1R10Value CB2_1_5I1R10P_sound) (by decide +kernel)
lemma CB2_1_5I1R10MassTerm_sound : CB2_1_5I1R10MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB2_1_5I1R10Value a))) :=
  entropyTerm_zero_ball (CB2_1_5I1R10Mass_sound)
lemma CB2_1_5I1R10H_sound_oai : CB2_1_5I1R10H.Encloses (homogeneousEntropy CB2_1_5I1R10Value) := by
  exact contains_sound (homogeneous_enclosed CB2_1_5I1R10Value CB2_1_5I1R10MassTerm_sound CB2_1_5I1R10Entropy_sound) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB2_1_5I1R10H_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB2_1_5I1R10H_sound_oai
