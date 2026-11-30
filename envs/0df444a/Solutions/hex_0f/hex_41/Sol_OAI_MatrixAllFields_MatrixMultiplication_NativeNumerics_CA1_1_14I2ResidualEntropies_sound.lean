-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_1_14I2ResidualEntropies_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T11:31:57.554425+00:00
-- url     : https://prove2.me/submissions/355878d9-da23-4c2e-a4ed-4430a0d8362e

import Mathlib
import Definitions.hex_26.hex_75.Def_OAIQ254M007
import Definitions.hex_0c.hex_0d.Def_OAIQ254M011
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_8f.hex_ee.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_checkLog_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_3a.hex_e5.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_A1_1_14Law_sound
import Theorems.hex_d8.hex_f8.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_1_14I2R0H_sound
import Theorems.hex_82.hex_90.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_1_14I2R10H_sound
import Theorems.hex_82.hex_80.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_1_14I2R11H_sound
import Theorems.hex_9e.hex_49.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_1_14I2R12H_sound
import Theorems.hex_8d.hex_51.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_1_14I2R13H_sound
import Theorems.hex_7f.hex_df.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_1_14I2R14H_sound
import Theorems.hex_1e.hex_93.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_1_14I2R15H_sound
import Theorems.hex_87.hex_98.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_1_14I2R16H_sound
import Theorems.hex_4e.hex_39.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_1_14I2R1H_sound
import Theorems.hex_2a.hex_0d.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_1_14I2R2H_sound
import Theorems.hex_a5.hex_73.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_entropyTerm_ball
import Theorems.hex_6a.hex_dd.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_halfTable_sound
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

theorem add_sound {a b : Ball} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (add a b).Encloses (x + y) := by
  unfold Encloses add
  simp only [Rat.cast_add]
  calc
    _ = |(x - (a.center : ℝ)) + (y - (b.center : ℝ))| := by congr 1; ring
    _ ≤ |x - (a.center : ℝ)| + |y - (b.center : ℝ)| := abs_add_le _ _
    _ ≤ _ := add_le_add hx hy

end Ball

end MatrixMultiplication.AllFieldCertificates

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SparseContraction
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section

namespace MatrixMultiplication.AllFieldInitialEntropyCertificate
open AllFieldParameters AllFieldCertificates AllFieldCertificates.Replay
open scoped BigOperators

lemma listSumBall_sound {α : Type*} (xs : List α) (b : α → Ball) (v : α → ℝ)
    (h : ∀ x ∈ xs, (b x).Encloses (v x)) :
    (listSumBall xs b).Encloses ((xs.map v).sum) := by
  induction xs with
  | nil => simpa [listSumBall] using Ball.exact_sound 0
  | cons x xs ih =>
    simpa only [listSumBall, List.foldr_cons, List.map_cons, List.sum_cons] using
      Ball.add_sound (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

lemma finSumBall_sound (n : ℕ) (b : Fin n → Ball) (v : Fin n → ℝ)
    (h : ∀ i, (b i).Encloses (v i)) :
    (finSumBall n b).Encloses (∑ i, v i) := by
  induction n with
  | zero => simpa [finSumBall] using Ball.exact_sound 0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact Ball.add_sound (h 0) (ih _ _ (fun i => h i.succ))

end MatrixMultiplication.AllFieldInitialEntropyCertificate

end
end

end MatrixAllFields

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators

lemma product_fin6_enclosed (bs : Fin 6 → Fin 6 → Ball) (v : PairSlot → ℝ)
    (h : ∀ i j, (bs i j).Encloses (v (i,j))) :
    (finSumBall 6 (fun i => finSumBall 6 (bs i))).Encloses (∑ s : PairSlot, v s) := by
  rw [Fintype.sum_prod_type]
  exact finSumBall_sound 6 _ _ (fun i => finSumBall_sound 6 _ _ (h i))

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

lemma pairSumBall_sound (bs : PairSlot → Ball) (v : PairSlot → ℝ)
    (h : ∀ a, (bs a).Encloses (v a)) :
    (pairSumBall bs).Encloses (∑ a, v a) := by
  exact product_fin6_enclosed _ _ (fun i j => h (i,j))

lemma entropyPair_enclosed (p : PairSlot → ℝ) (bs : PairSlot → Ball)
    (h : ∀ i, (bs i).Encloses (Foundation.entropyTerm (p i))) :
    (pairSumBall bs).Encloses (Foundation.finiteEntropy p) :=
  pairSumBall_sound _ _ h

lemma residualBall_sound_on {A : Type*} [Fintype A] (support : List Shape)
    (bs : Shape → Ball) (p : Shape → ℝ) (priority : Placement) (position : Fin 3)
    (bq : Shape → A → Ball) (q : Shape → A → ℝ)
    (hp : ∀ u ∈ support, (bs u).Encloses (p u))
    (hq : ∀ u ∈ support, ∀ a, (bq u a).Encloses (q u a)) (k : Fin 17) (a : A) :
    (residualBall support bs priority position bq k a).Encloses
      (residualLaw support p priority position q k a) := by
  apply listSumBall_sound
  intro u hu
  by_cases hk : ¬ designated priority position u ∧ u (priority position) = k.val
  · simpa only [ite_eq_left hk] using Ball.mul_sound (hp u hu) (hq u hu a)
  · simpa only [hk, ite_false, if_false, Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA1_1_14I2
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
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
lemma CA1_1_14I2R3Raw_sound (a : PairSlot) :
    (CA1_1_14I2R3Raw a).Encloses (CA1_1_14I2R3Value a) := by
  exact residualBall_sound_on (below (shape 1 1 14)) A1_1_14Law (fun u => (stageALaw (shape 1 1 14) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A1_1_14Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 1 1 14) (show (shape 1 1 14) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 3 a
lemma CA1_1_14I2R3Certificates_valid :
    CA1_1_14I2R3Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA1_1_14I2R3P_check : ∀ a : PairSlot, contains (CA1_1_14I2R3Raw a) (CA1_1_14I2R3P a) = true := by
  decide +kernel
lemma CA1_1_14I2R3P_sound (a : PairSlot) :
    (CA1_1_14I2R3P a).Encloses (CA1_1_14I2R3Value a) :=
  contains_sound (CA1_1_14I2R3Raw_sound a) (CA1_1_14I2R3P_check a)
lemma CA1_1_14I2R3Terms_sound (a : PairSlot) :
    (CA1_1_14I2R3Terms a).Encloses (Foundation.entropyTerm (CA1_1_14I2R3Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA1_1_14I2R3Certificates_valid
    (CA1_1_14I2R3CertificateIndex a) (CA1_1_14I2R3P_sound a)
lemma CA1_1_14I2R3Entropy_sound : CA1_1_14I2R3Entropy.Encloses (Foundation.finiteEntropy CA1_1_14I2R3Value) := by
  exact contains_sound (entropyPair_enclosed CA1_1_14I2R3Value CA1_1_14I2R3Terms CA1_1_14I2R3Terms_sound) (by decide +kernel)
lemma CA1_1_14I2R3Mass_sound : CA1_1_14I2R3Mass.Encloses (∑ a, CA1_1_14I2R3Value a) := by
  exact contains_sound (pairSumBall_sound CA1_1_14I2R3P CA1_1_14I2R3Value CA1_1_14I2R3P_sound) (by decide +kernel)
lemma CA1_1_14I2R3MassTerm_sound : CA1_1_14I2R3MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_1_14I2R3Value a))) :=
  entropyTerm_zero_ball (CA1_1_14I2R3Mass_sound)
lemma CA1_1_14I2R3H_sound : CA1_1_14I2R3H.Encloses (homogeneousEntropy CA1_1_14I2R3Value) := by
  exact contains_sound (homogeneous_enclosed CA1_1_14I2R3Value CA1_1_14I2R3MassTerm_sound CA1_1_14I2R3Entropy_sound) (by decide +kernel)
lemma CA1_1_14I2R4Raw_sound (a : PairSlot) :
    (CA1_1_14I2R4Raw a).Encloses (CA1_1_14I2R4Value a) := by
  exact residualBall_sound_on (below (shape 1 1 14)) A1_1_14Law (fun u => (stageALaw (shape 1 1 14) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A1_1_14Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 1 1 14) (show (shape 1 1 14) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 4 a
lemma CA1_1_14I2R4Certificates_valid :
    CA1_1_14I2R4Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA1_1_14I2R4P_check : ∀ a : PairSlot, contains (CA1_1_14I2R4Raw a) (CA1_1_14I2R4P a) = true := by
  decide +kernel
lemma CA1_1_14I2R4P_sound (a : PairSlot) :
    (CA1_1_14I2R4P a).Encloses (CA1_1_14I2R4Value a) :=
  contains_sound (CA1_1_14I2R4Raw_sound a) (CA1_1_14I2R4P_check a)
lemma CA1_1_14I2R4Terms_sound (a : PairSlot) :
    (CA1_1_14I2R4Terms a).Encloses (Foundation.entropyTerm (CA1_1_14I2R4Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA1_1_14I2R4Certificates_valid
    (CA1_1_14I2R4CertificateIndex a) (CA1_1_14I2R4P_sound a)
lemma CA1_1_14I2R4Entropy_sound : CA1_1_14I2R4Entropy.Encloses (Foundation.finiteEntropy CA1_1_14I2R4Value) := by
  exact contains_sound (entropyPair_enclosed CA1_1_14I2R4Value CA1_1_14I2R4Terms CA1_1_14I2R4Terms_sound) (by decide +kernel)
lemma CA1_1_14I2R4Mass_sound : CA1_1_14I2R4Mass.Encloses (∑ a, CA1_1_14I2R4Value a) := by
  exact contains_sound (pairSumBall_sound CA1_1_14I2R4P CA1_1_14I2R4Value CA1_1_14I2R4P_sound) (by decide +kernel)
lemma CA1_1_14I2R4MassTerm_sound : CA1_1_14I2R4MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_1_14I2R4Value a))) :=
  entropyTerm_zero_ball (CA1_1_14I2R4Mass_sound)
lemma CA1_1_14I2R4H_sound : CA1_1_14I2R4H.Encloses (homogeneousEntropy CA1_1_14I2R4Value) := by
  exact contains_sound (homogeneous_enclosed CA1_1_14I2R4Value CA1_1_14I2R4MassTerm_sound CA1_1_14I2R4Entropy_sound) (by decide +kernel)
lemma CA1_1_14I2R5Raw_sound (a : PairSlot) :
    (CA1_1_14I2R5Raw a).Encloses (CA1_1_14I2R5Value a) := by
  exact residualBall_sound_on (below (shape 1 1 14)) A1_1_14Law (fun u => (stageALaw (shape 1 1 14) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A1_1_14Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 1 1 14) (show (shape 1 1 14) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 5 a
lemma CA1_1_14I2R5Certificates_valid :
    CA1_1_14I2R5Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA1_1_14I2R5P_check : ∀ a : PairSlot, contains (CA1_1_14I2R5Raw a) (CA1_1_14I2R5P a) = true := by
  decide +kernel
lemma CA1_1_14I2R5P_sound (a : PairSlot) :
    (CA1_1_14I2R5P a).Encloses (CA1_1_14I2R5Value a) :=
  contains_sound (CA1_1_14I2R5Raw_sound a) (CA1_1_14I2R5P_check a)
lemma CA1_1_14I2R5Terms_sound (a : PairSlot) :
    (CA1_1_14I2R5Terms a).Encloses (Foundation.entropyTerm (CA1_1_14I2R5Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA1_1_14I2R5Certificates_valid
    (CA1_1_14I2R5CertificateIndex a) (CA1_1_14I2R5P_sound a)
lemma CA1_1_14I2R5Entropy_sound : CA1_1_14I2R5Entropy.Encloses (Foundation.finiteEntropy CA1_1_14I2R5Value) := by
  exact contains_sound (entropyPair_enclosed CA1_1_14I2R5Value CA1_1_14I2R5Terms CA1_1_14I2R5Terms_sound) (by decide +kernel)
lemma CA1_1_14I2R5Mass_sound : CA1_1_14I2R5Mass.Encloses (∑ a, CA1_1_14I2R5Value a) := by
  exact contains_sound (pairSumBall_sound CA1_1_14I2R5P CA1_1_14I2R5Value CA1_1_14I2R5P_sound) (by decide +kernel)
lemma CA1_1_14I2R5MassTerm_sound : CA1_1_14I2R5MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_1_14I2R5Value a))) :=
  entropyTerm_zero_ball (CA1_1_14I2R5Mass_sound)
lemma CA1_1_14I2R5H_sound : CA1_1_14I2R5H.Encloses (homogeneousEntropy CA1_1_14I2R5Value) := by
  exact contains_sound (homogeneous_enclosed CA1_1_14I2R5Value CA1_1_14I2R5MassTerm_sound CA1_1_14I2R5Entropy_sound) (by decide +kernel)
lemma CA1_1_14I2R6Raw_sound (a : PairSlot) :
    (CA1_1_14I2R6Raw a).Encloses (CA1_1_14I2R6Value a) := by
  exact residualBall_sound_on (below (shape 1 1 14)) A1_1_14Law (fun u => (stageALaw (shape 1 1 14) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A1_1_14Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 1 1 14) (show (shape 1 1 14) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 6 a
lemma CA1_1_14I2R6Certificates_valid :
    CA1_1_14I2R6Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA1_1_14I2R6P_check : ∀ a : PairSlot, contains (CA1_1_14I2R6Raw a) (CA1_1_14I2R6P a) = true := by
  decide +kernel
lemma CA1_1_14I2R6P_sound (a : PairSlot) :
    (CA1_1_14I2R6P a).Encloses (CA1_1_14I2R6Value a) :=
  contains_sound (CA1_1_14I2R6Raw_sound a) (CA1_1_14I2R6P_check a)
lemma CA1_1_14I2R6Terms_sound (a : PairSlot) :
    (CA1_1_14I2R6Terms a).Encloses (Foundation.entropyTerm (CA1_1_14I2R6Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA1_1_14I2R6Certificates_valid
    (CA1_1_14I2R6CertificateIndex a) (CA1_1_14I2R6P_sound a)
lemma CA1_1_14I2R6Entropy_sound : CA1_1_14I2R6Entropy.Encloses (Foundation.finiteEntropy CA1_1_14I2R6Value) := by
  exact contains_sound (entropyPair_enclosed CA1_1_14I2R6Value CA1_1_14I2R6Terms CA1_1_14I2R6Terms_sound) (by decide +kernel)
lemma CA1_1_14I2R6Mass_sound : CA1_1_14I2R6Mass.Encloses (∑ a, CA1_1_14I2R6Value a) := by
  exact contains_sound (pairSumBall_sound CA1_1_14I2R6P CA1_1_14I2R6Value CA1_1_14I2R6P_sound) (by decide +kernel)
lemma CA1_1_14I2R6MassTermLog_sound : CA1_1_14I2R6MassTermLog.Encloses (Real.log ((∑ a, CA1_1_14I2R6Value a))) := by
  exact checkLog_sound logTwoBall_sound (CA1_1_14I2R6Mass_sound) (w := CA1_1_14I2R6MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CA1_1_14I2R6MassTerm_sound : CA1_1_14I2R6MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_1_14I2R6Value a))) := by
  exact contains_sound (entropyTerm_ball (CA1_1_14I2R6Mass_sound) CA1_1_14I2R6MassTermLog_sound) (by decide +kernel)
lemma CA1_1_14I2R6H_sound : CA1_1_14I2R6H.Encloses (homogeneousEntropy CA1_1_14I2R6Value) := by
  exact contains_sound (homogeneous_enclosed CA1_1_14I2R6Value CA1_1_14I2R6MassTerm_sound CA1_1_14I2R6Entropy_sound) (by decide +kernel)
lemma CA1_1_14I2R7Raw_sound (a : PairSlot) :
    (CA1_1_14I2R7Raw a).Encloses (CA1_1_14I2R7Value a) := by
  exact residualBall_sound_on (below (shape 1 1 14)) A1_1_14Law (fun u => (stageALaw (shape 1 1 14) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A1_1_14Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 1 1 14) (show (shape 1 1 14) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 7 a
lemma CA1_1_14I2R7Certificates_valid :
    CA1_1_14I2R7Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA1_1_14I2R7P_check : ∀ a : PairSlot, contains (CA1_1_14I2R7Raw a) (CA1_1_14I2R7P a) = true := by
  decide +kernel
lemma CA1_1_14I2R7P_sound (a : PairSlot) :
    (CA1_1_14I2R7P a).Encloses (CA1_1_14I2R7Value a) :=
  contains_sound (CA1_1_14I2R7Raw_sound a) (CA1_1_14I2R7P_check a)
lemma CA1_1_14I2R7Terms_sound (a : PairSlot) :
    (CA1_1_14I2R7Terms a).Encloses (Foundation.entropyTerm (CA1_1_14I2R7Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA1_1_14I2R7Certificates_valid
    (CA1_1_14I2R7CertificateIndex a) (CA1_1_14I2R7P_sound a)
lemma CA1_1_14I2R7Entropy_sound : CA1_1_14I2R7Entropy.Encloses (Foundation.finiteEntropy CA1_1_14I2R7Value) := by
  exact contains_sound (entropyPair_enclosed CA1_1_14I2R7Value CA1_1_14I2R7Terms CA1_1_14I2R7Terms_sound) (by decide +kernel)
lemma CA1_1_14I2R7Mass_sound : CA1_1_14I2R7Mass.Encloses (∑ a, CA1_1_14I2R7Value a) := by
  exact contains_sound (pairSumBall_sound CA1_1_14I2R7P CA1_1_14I2R7Value CA1_1_14I2R7P_sound) (by decide +kernel)
lemma CA1_1_14I2R7MassTerm_sound : CA1_1_14I2R7MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_1_14I2R7Value a))) :=
  entropyTerm_zero_ball (CA1_1_14I2R7Mass_sound)
lemma CA1_1_14I2R7H_sound : CA1_1_14I2R7H.Encloses (homogeneousEntropy CA1_1_14I2R7Value) := by
  exact contains_sound (homogeneous_enclosed CA1_1_14I2R7Value CA1_1_14I2R7MassTerm_sound CA1_1_14I2R7Entropy_sound) (by decide +kernel)
lemma CA1_1_14I2R8Raw_sound (a : PairSlot) :
    (CA1_1_14I2R8Raw a).Encloses (CA1_1_14I2R8Value a) := by
  exact residualBall_sound_on (below (shape 1 1 14)) A1_1_14Law (fun u => (stageALaw (shape 1 1 14) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A1_1_14Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 1 1 14) (show (shape 1 1 14) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 8 a
lemma CA1_1_14I2R8Certificates_valid :
    CA1_1_14I2R8Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA1_1_14I2R8P_check : ∀ a : PairSlot, contains (CA1_1_14I2R8Raw a) (CA1_1_14I2R8P a) = true := by
  decide +kernel
lemma CA1_1_14I2R8P_sound (a : PairSlot) :
    (CA1_1_14I2R8P a).Encloses (CA1_1_14I2R8Value a) :=
  contains_sound (CA1_1_14I2R8Raw_sound a) (CA1_1_14I2R8P_check a)
lemma CA1_1_14I2R8Terms_sound (a : PairSlot) :
    (CA1_1_14I2R8Terms a).Encloses (Foundation.entropyTerm (CA1_1_14I2R8Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA1_1_14I2R8Certificates_valid
    (CA1_1_14I2R8CertificateIndex a) (CA1_1_14I2R8P_sound a)
lemma CA1_1_14I2R8Entropy_sound : CA1_1_14I2R8Entropy.Encloses (Foundation.finiteEntropy CA1_1_14I2R8Value) := by
  exact contains_sound (entropyPair_enclosed CA1_1_14I2R8Value CA1_1_14I2R8Terms CA1_1_14I2R8Terms_sound) (by decide +kernel)
lemma CA1_1_14I2R8Mass_sound : CA1_1_14I2R8Mass.Encloses (∑ a, CA1_1_14I2R8Value a) := by
  exact contains_sound (pairSumBall_sound CA1_1_14I2R8P CA1_1_14I2R8Value CA1_1_14I2R8P_sound) (by decide +kernel)
lemma CA1_1_14I2R8MassTerm_sound : CA1_1_14I2R8MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_1_14I2R8Value a))) :=
  entropyTerm_zero_ball (CA1_1_14I2R8Mass_sound)
lemma CA1_1_14I2R8H_sound : CA1_1_14I2R8H.Encloses (homogeneousEntropy CA1_1_14I2R8Value) := by
  exact contains_sound (homogeneous_enclosed CA1_1_14I2R8Value CA1_1_14I2R8MassTerm_sound CA1_1_14I2R8Entropy_sound) (by decide +kernel)
lemma CA1_1_14I2R9Raw_sound (a : PairSlot) :
    (CA1_1_14I2R9Raw a).Encloses (CA1_1_14I2R9Value a) := by
  exact residualBall_sound_on (below (shape 1 1 14)) A1_1_14Law (fun u => (stageALaw (shape 1 1 14) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A1_1_14Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 1 1 14) (show (shape 1 1 14) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 9 a
lemma CA1_1_14I2R9Certificates_valid :
    CA1_1_14I2R9Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA1_1_14I2R9P_check : ∀ a : PairSlot, contains (CA1_1_14I2R9Raw a) (CA1_1_14I2R9P a) = true := by
  decide +kernel
lemma CA1_1_14I2R9P_sound (a : PairSlot) :
    (CA1_1_14I2R9P a).Encloses (CA1_1_14I2R9Value a) :=
  contains_sound (CA1_1_14I2R9Raw_sound a) (CA1_1_14I2R9P_check a)
lemma CA1_1_14I2R9Terms_sound (a : PairSlot) :
    (CA1_1_14I2R9Terms a).Encloses (Foundation.entropyTerm (CA1_1_14I2R9Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA1_1_14I2R9Certificates_valid
    (CA1_1_14I2R9CertificateIndex a) (CA1_1_14I2R9P_sound a)
lemma CA1_1_14I2R9Entropy_sound : CA1_1_14I2R9Entropy.Encloses (Foundation.finiteEntropy CA1_1_14I2R9Value) := by
  exact contains_sound (entropyPair_enclosed CA1_1_14I2R9Value CA1_1_14I2R9Terms CA1_1_14I2R9Terms_sound) (by decide +kernel)
lemma CA1_1_14I2R9Mass_sound : CA1_1_14I2R9Mass.Encloses (∑ a, CA1_1_14I2R9Value a) := by
  exact contains_sound (pairSumBall_sound CA1_1_14I2R9P CA1_1_14I2R9Value CA1_1_14I2R9P_sound) (by decide +kernel)
lemma CA1_1_14I2R9MassTerm_sound : CA1_1_14I2R9MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_1_14I2R9Value a))) :=
  entropyTerm_zero_ball (CA1_1_14I2R9Mass_sound)
lemma CA1_1_14I2R9H_sound : CA1_1_14I2R9H.Encloses (homogeneousEntropy CA1_1_14I2R9Value) := by
  exact contains_sound (homogeneous_enclosed CA1_1_14I2R9Value CA1_1_14I2R9MassTerm_sound CA1_1_14I2R9Entropy_sound) (by decide +kernel)
lemma CA1_1_14I2ResidualEntropies_sound_oai (k : Fin 17) :
    (CA1_1_14I2ResidualEntropies k).Encloses (homogeneousEntropy
      (residualLaw (below (shape 1 1 14)) (fun u => (stageALaw (shape 1 1 14) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) k)) := by
  fin_cases k
  · exact CA1_1_14I2R0H_sound
  · exact CA1_1_14I2R1H_sound
  · exact CA1_1_14I2R2H_sound
  · exact CA1_1_14I2R3H_sound
  · exact CA1_1_14I2R4H_sound
  · exact CA1_1_14I2R5H_sound
  · exact CA1_1_14I2R6H_sound
  · exact CA1_1_14I2R7H_sound
  · exact CA1_1_14I2R8H_sound
  · exact CA1_1_14I2R9H_sound
  · exact CA1_1_14I2R10H_sound
  · exact CA1_1_14I2R11H_sound
  · exact CA1_1_14I2R12H_sound
  · exact CA1_1_14I2R13H_sound
  · exact CA1_1_14I2R14H_sound
  · exact CA1_1_14I2R15H_sound
  · exact CA1_1_14I2R16H_sound

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_1_14I2ResidualEntropies_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_1_14I2ResidualEntropies_sound_oai
