-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_7_8I1_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T15:30:04.940231+00:00
-- url     : https://prove2.me/submissions/6a5890b0-990b-4438-b354-7e2e29c9a9f0

import Mathlib
import Definitions.hex_0c.hex_0d.Def_OAIQ254M011
import Definitions.hex_41.hex_ce.Def_OAIQ254M012
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_e5.hex_62.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_finSumBall_sound
import Theorems.hex_64.hex_6b.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_A1_7_8Law_sound
import Theorems.hex_31.hex_f7.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1PairH_sound
import Theorems.hex_0b.hex_93.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R0H_sound
import Theorems.hex_eb.hex_57.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R10H_sound
import Theorems.hex_f5.hex_e5.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R11H_sound
import Theorems.hex_60.hex_aa.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R12H_sound
import Theorems.hex_2c.hex_91.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R13H_sound
import Theorems.hex_fc.hex_9a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R14P_sound
import Theorems.hex_e5.hex_2d.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R14Terms_sound
import Theorems.hex_87.hex_c1.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R15Terms_sound
import Theorems.hex_e0.hex_e8.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R16H_sound
import Theorems.hex_8b.hex_e4.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R1H_sound
import Theorems.hex_e5.hex_5b.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R2H_sound
import Theorems.hex_05.hex_2b.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R3H_sound
import Theorems.hex_f1.hex_46.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R4H_sound
import Theorems.hex_4b.hex_dd.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R5H_sound
import Theorems.hex_a2.hex_e6.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R6H_sound
import Theorems.hex_68.hex_cf.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R7H_sound
import Theorems.hex_5f.hex_3d.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R8H_sound
import Theorems.hex_c8.hex_40.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R9Raw_sound
import Theorems.hex_93.hex_ed.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1R9Terms_sound
import Theorems.hex_1e.hex_3e.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_7_8I1Singleton_sound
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

theorem neg_sound {a : Ball} {x : ℝ} (hx : a.Encloses x) :
    (neg a).Encloses (-x) := by
  simpa only [Encloses, neg, Rat.cast_neg, neg_sub_neg, abs_sub_comm] using hx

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
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA1_7_8I1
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
lemma CA1_7_8I1R9P_check : ∀ a : PairSlot, contains (CA1_7_8I1R9Raw a) (CA1_7_8I1R9P a) = true := by
  decide +kernel
lemma CA1_7_8I1R9P_sound (a : PairSlot) :
    (CA1_7_8I1R9P a).Encloses (CA1_7_8I1R9Value a) :=
  contains_sound (CA1_7_8I1R9Raw_sound a) (CA1_7_8I1R9P_check a)
lemma CA1_7_8I1R9Entropy_sound : CA1_7_8I1R9Entropy.Encloses (Foundation.finiteEntropy CA1_7_8I1R9Value) := by
  exact contains_sound (entropyPair_enclosed CA1_7_8I1R9Value CA1_7_8I1R9Terms CA1_7_8I1R9Terms_sound) (by decide +kernel)
lemma CA1_7_8I1R9Mass_sound : CA1_7_8I1R9Mass.Encloses (∑ a, CA1_7_8I1R9Value a) := by
  exact contains_sound (pairSumBall_sound CA1_7_8I1R9P CA1_7_8I1R9Value CA1_7_8I1R9P_sound) (by decide +kernel)
lemma CA1_7_8I1R9MassTerm_sound : CA1_7_8I1R9MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_7_8I1R9Value a))) :=
  entropyTerm_zero_ball (CA1_7_8I1R9Mass_sound)
lemma CA1_7_8I1R9H_sound : CA1_7_8I1R9H.Encloses (homogeneousEntropy CA1_7_8I1R9Value) := by
  exact contains_sound (homogeneous_enclosed CA1_7_8I1R9Value CA1_7_8I1R9MassTerm_sound CA1_7_8I1R9Entropy_sound) (by decide +kernel)
lemma CA1_7_8I1R14Entropy_sound : CA1_7_8I1R14Entropy.Encloses (Foundation.finiteEntropy CA1_7_8I1R14Value) := by
  exact contains_sound (entropyPair_enclosed CA1_7_8I1R14Value CA1_7_8I1R14Terms CA1_7_8I1R14Terms_sound) (by decide +kernel)
lemma CA1_7_8I1R14Mass_sound : CA1_7_8I1R14Mass.Encloses (∑ a, CA1_7_8I1R14Value a) := by
  exact contains_sound (pairSumBall_sound CA1_7_8I1R14P CA1_7_8I1R14Value CA1_7_8I1R14P_sound) (by decide +kernel)
lemma CA1_7_8I1R14MassTerm_sound : CA1_7_8I1R14MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_7_8I1R14Value a))) :=
  entropyTerm_zero_ball (CA1_7_8I1R14Mass_sound)
lemma CA1_7_8I1R14H_sound : CA1_7_8I1R14H.Encloses (homogeneousEntropy CA1_7_8I1R14Value) := by
  exact contains_sound (homogeneous_enclosed CA1_7_8I1R14Value CA1_7_8I1R14MassTerm_sound CA1_7_8I1R14Entropy_sound) (by decide +kernel)
lemma CA1_7_8I1R15Raw_sound (a : PairSlot) :
    (CA1_7_8I1R15Raw a).Encloses (CA1_7_8I1R15Value a) := by
  exact residualBall_sound_on (below (shape 1 7 8)) A1_7_8Law (fun u => (stageALaw (shape 1 7 8) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u => halfTable u ((Equiv.refl (Fin 3)) 1)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) (fun u _ => A1_7_8Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 1 7 8) (show (shape 1 7 8) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 1) a) 15 a
lemma CA1_7_8I1R15P_check : ∀ a : PairSlot, contains (CA1_7_8I1R15Raw a) (CA1_7_8I1R15P a) = true := by
  decide +kernel
lemma CA1_7_8I1R15P_sound (a : PairSlot) :
    (CA1_7_8I1R15P a).Encloses (CA1_7_8I1R15Value a) :=
  contains_sound (CA1_7_8I1R15Raw_sound a) (CA1_7_8I1R15P_check a)
lemma CA1_7_8I1R15Entropy_sound : CA1_7_8I1R15Entropy.Encloses (Foundation.finiteEntropy CA1_7_8I1R15Value) := by
  exact contains_sound (entropyPair_enclosed CA1_7_8I1R15Value CA1_7_8I1R15Terms CA1_7_8I1R15Terms_sound) (by decide +kernel)
lemma CA1_7_8I1R15Mass_sound : CA1_7_8I1R15Mass.Encloses (∑ a, CA1_7_8I1R15Value a) := by
  exact contains_sound (pairSumBall_sound CA1_7_8I1R15P CA1_7_8I1R15Value CA1_7_8I1R15P_sound) (by decide +kernel)
lemma CA1_7_8I1R15MassTerm_sound : CA1_7_8I1R15MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_7_8I1R15Value a))) :=
  entropyTerm_zero_ball (CA1_7_8I1R15Mass_sound)
lemma CA1_7_8I1R15H_sound : CA1_7_8I1R15H.Encloses (homogeneousEntropy CA1_7_8I1R15Value) := by
  exact contains_sound (homogeneous_enclosed CA1_7_8I1R15Value CA1_7_8I1R15MassTerm_sound CA1_7_8I1R15Entropy_sound) (by decide +kernel)
lemma CA1_7_8I1ResidualEntropies_sound (k : Fin 17) :
    (CA1_7_8I1ResidualEntropies k).Encloses (homogeneousEntropy
      (residualLaw (below (shape 1 7 8)) (fun u => (stageALaw (shape 1 7 8) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) k)) := by
  fin_cases k
  · exact CA1_7_8I1R0H_sound
  · exact CA1_7_8I1R1H_sound
  · exact CA1_7_8I1R2H_sound
  · exact CA1_7_8I1R3H_sound
  · exact CA1_7_8I1R4H_sound
  · exact CA1_7_8I1R5H_sound
  · exact CA1_7_8I1R6H_sound
  · exact CA1_7_8I1R7H_sound
  · exact CA1_7_8I1R8H_sound
  · exact CA1_7_8I1R9H_sound
  · exact CA1_7_8I1R10H_sound
  · exact CA1_7_8I1R11H_sound
  · exact CA1_7_8I1R12H_sound
  · exact CA1_7_8I1R13H_sound
  · exact CA1_7_8I1R14H_sound
  · exact CA1_7_8I1R15H_sound
  · exact CA1_7_8I1R16H_sound
lemma CA1_7_8I1Group_sound : CA1_7_8I1Group.Encloses
    (groupedEntropy (below (shape 1 7 8)) (fun u => (stageALaw (shape 1 7 8) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ))) := by
  exact contains_sound (Ball.add_sound CA1_7_8I1Singleton_sound
    (finSumBall_sound 17 CA1_7_8I1ResidualEntropies _ CA1_7_8I1ResidualEntropies_sound)) (by decide +kernel)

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
lemma CA1_7_8I1_sound_oai : CA1_7_8I1H.Encloses (stageACapacity (shape 1 7 8) 1) := by
  have hb := contains_sound (Ball.add_sound CA1_7_8I1PairH_sound
    (Ball.neg_sound (Ball.mul_sound
      (by simpa only [Rat.cast_ofNat] using Ball.exact_sound 2) CA1_7_8I1Group_sound)))
    (show contains (.add CA1_7_8I1PairH (.neg (.mul (.exact 2) CA1_7_8I1Group))) CA1_7_8I1H = true by decide +kernel)
  unfold CA1_7_8I1PairValue at hb
  simpa only [stageACapacity, nativeCapacity,
    show (1 : Fin 3) ≠ 0 by decide, ite_false, if_false, sub_eq_add_neg] using hb

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_7_8I1_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_7_8I1_sound_oai
