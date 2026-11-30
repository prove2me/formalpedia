-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB4_2_2I1R13H_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T14:43:12.922723+00:00
-- url     : https://prove2.me/submissions/cc08d71c-8fa5-4bdf-84d7-cdcb1046ae84

import Mathlib
import Definitions.hex_27.hex_8b.Def_OAIQ254M010
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_e5.hex_62.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_finSumBall_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_68.hex_86.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB4_2_2I1R13Raw_sound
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
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityB_CapB4_2_2I1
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
lemma CB4_2_2I1R13Certificates_valid :
    CB4_2_2I1R13Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CB4_2_2I1R13P_check : ∀ a : Fin 6, contains (CB4_2_2I1R13Raw a) (CB4_2_2I1R13P a) = true := by
  decide +kernel
lemma CB4_2_2I1R13P_sound (a : Fin 6) :
    (CB4_2_2I1R13P a).Encloses (CB4_2_2I1R13Value a) :=
  contains_sound (CB4_2_2I1R13Raw_sound a) (CB4_2_2I1R13P_check a)
lemma CB4_2_2I1R13Terms_sound (a : Fin 6) :
    (CB4_2_2I1R13Terms a).Encloses (Foundation.entropyTerm (CB4_2_2I1R13Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CB4_2_2I1R13Certificates_valid
    (CB4_2_2I1R13CertificateIndex a) (CB4_2_2I1R13P_sound a)
lemma CB4_2_2I1R13Entropy_sound : CB4_2_2I1R13Entropy.Encloses (Foundation.finiteEntropy CB4_2_2I1R13Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB4_2_2I1R13Value CB4_2_2I1R13Terms CB4_2_2I1R13Terms_sound) (by decide +kernel)
lemma CB4_2_2I1R13Mass_sound : CB4_2_2I1R13Mass.Encloses (∑ a, CB4_2_2I1R13Value a) := by
  exact contains_sound (finSumBall_sound 6 CB4_2_2I1R13P CB4_2_2I1R13Value CB4_2_2I1R13P_sound) (by decide +kernel)
lemma CB4_2_2I1R13MassTerm_sound : CB4_2_2I1R13MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB4_2_2I1R13Value a))) :=
  entropyTerm_zero_ball (CB4_2_2I1R13Mass_sound)
lemma CB4_2_2I1R13H_sound_oai : CB4_2_2I1R13H.Encloses (homogeneousEntropy CB4_2_2I1R13Value) := by
  exact contains_sound (homogeneous_enclosed CB4_2_2I1R13Value CB4_2_2I1R13MassTerm_sound CB4_2_2I1R13Entropy_sound) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB4_2_2I1R13H_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB4_2_2I1R13H_sound_oai
