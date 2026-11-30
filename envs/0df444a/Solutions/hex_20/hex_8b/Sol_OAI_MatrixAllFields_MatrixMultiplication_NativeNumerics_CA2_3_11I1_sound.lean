-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_3_11I1_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T12:23:48.057414+00:00
-- url     : https://prove2.me/submissions/b782f61e-9b79-4f4b-9993-65972e7b282b

import Mathlib
import Definitions.hex_0c.hex_0d.Def_OAIQ254M011
import Definitions.hex_41.hex_ce.Def_OAIQ254M012
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_e5.hex_62.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_finSumBall_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_81.hex_db.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_A2_3_11Law_sound
import Theorems.hex_9b.hex_f9.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1PairH_sound
import Theorems.hex_07.hex_e6.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R0MassTerm_sound
import Theorems.hex_b4.hex_a4.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R10H_sound
import Theorems.hex_e3.hex_e1.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R11H_sound
import Theorems.hex_e7.hex_bc.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R12H_sound
import Theorems.hex_8e.hex_c6.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R13H_sound
import Theorems.hex_e1.hex_1a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R14H_sound
import Theorems.hex_1e.hex_0a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R15H_sound
import Theorems.hex_34.hex_71.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R16H_sound
import Theorems.hex_5c.hex_27.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R1H_sound
import Theorems.hex_b3.hex_0f.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R2H_sound
import Theorems.hex_5d.hex_91.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R3H_sound
import Theorems.hex_22.hex_d6.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R4H_sound
import Theorems.hex_13.hex_0a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R5H_sound
import Theorems.hex_90.hex_90.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R6H_sound
import Theorems.hex_8b.hex_2a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R7H_sound
import Theorems.hex_d6.hex_29.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R8H_sound
import Theorems.hex_8b.hex_a0.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I1R9H_sound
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

lemma singletonBall_sound {A : Type*} [Fintype A] (support : List Shape)
    (bs : Shape → Ball) (p : Shape → ℝ) (priority : Placement) (position : Fin 3)
    (be : Shape → Ball) (q : Shape → A → ℝ)
    (hp : ∀ u ∈ support, (bs u).Encloses (p u))
    (he : ∀ u ∈ support, designated priority position u →
      (be u).Encloses (homogeneousEntropy (q u))) :
    (singletonBall support bs priority position be).Encloses
      (singletonEntropy support p priority position q) := by
  apply listSumBall_sound
  intro u hu
  by_cases hk : designated priority position u
  · simpa only [hk, ite_true, if_true] using Ball.mul_sound (hp u hu) (he u hu hk)
  · simpa only [hk, ite_false, if_false, Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SplitA2_3_11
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
lemma A2_3_11_below : below (shape 2 3 11) = [
  (shape 0 0 8),
  (shape 0 1 7),
  (shape 0 2 6),
  (shape 0 3 5),
  (shape 1 0 7),
  (shape 1 1 6),
  (shape 1 2 5),
  (shape 1 3 4),
  (shape 2 0 6),
  (shape 2 1 5),
  (shape 2 2 4),
  (shape 2 3 3)] := by decide +kernel

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA2_3_11I1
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
lemma CA2_3_11I1R0Raw_sound (a : PairSlot) :
    (CA2_3_11I1R0Raw a).Encloses (CA2_3_11I1R0Value a) := by
  exact residualBall_sound_on (below (shape 2 3 11)) A2_3_11Law (fun u => (stageALaw (shape 2 3 11) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u => halfTable u ((Equiv.refl (Fin 3)) 1)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) (fun u _ => A2_3_11Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 3 11) (show (shape 2 3 11) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 1) a) 0 a
lemma CA2_3_11I1R0Certificates_valid :
    CA2_3_11I1R0Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_3_11I1R0P_check : ∀ a : PairSlot, contains (CA2_3_11I1R0Raw a) (CA2_3_11I1R0P a) = true := by
  decide +kernel
lemma CA2_3_11I1R0P_sound (a : PairSlot) :
    (CA2_3_11I1R0P a).Encloses (CA2_3_11I1R0Value a) :=
  contains_sound (CA2_3_11I1R0Raw_sound a) (CA2_3_11I1R0P_check a)
lemma CA2_3_11I1R0Terms_sound (a : PairSlot) :
    (CA2_3_11I1R0Terms a).Encloses (Foundation.entropyTerm (CA2_3_11I1R0Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_3_11I1R0Certificates_valid
    (CA2_3_11I1R0CertificateIndex a) (CA2_3_11I1R0P_sound a)
lemma CA2_3_11I1R0Entropy_sound : CA2_3_11I1R0Entropy.Encloses (Foundation.finiteEntropy CA2_3_11I1R0Value) := by
  exact contains_sound (entropyPair_enclosed CA2_3_11I1R0Value CA2_3_11I1R0Terms CA2_3_11I1R0Terms_sound) (by decide +kernel)
lemma CA2_3_11I1R0H_sound : CA2_3_11I1R0H.Encloses (homogeneousEntropy CA2_3_11I1R0Value) := by
  exact contains_sound (homogeneous_enclosed CA2_3_11I1R0Value CA2_3_11I1R0MassTerm_sound CA2_3_11I1R0Entropy_sound) (by decide +kernel)
lemma CA2_3_11I1ResidualEntropies_sound (k : Fin 17) :
    (CA2_3_11I1ResidualEntropies k).Encloses (homogeneousEntropy
      (residualLaw (below (shape 2 3 11)) (fun u => (stageALaw (shape 2 3 11) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) k)) := by
  fin_cases k
  · exact CA2_3_11I1R0H_sound
  · exact CA2_3_11I1R1H_sound
  · exact CA2_3_11I1R2H_sound
  · exact CA2_3_11I1R3H_sound
  · exact CA2_3_11I1R4H_sound
  · exact CA2_3_11I1R5H_sound
  · exact CA2_3_11I1R6H_sound
  · exact CA2_3_11I1R7H_sound
  · exact CA2_3_11I1R8H_sound
  · exact CA2_3_11I1R9H_sound
  · exact CA2_3_11I1R10H_sound
  · exact CA2_3_11I1R11H_sound
  · exact CA2_3_11I1R12H_sound
  · exact CA2_3_11I1R13H_sound
  · exact CA2_3_11I1R14H_sound
  · exact CA2_3_11I1R15H_sound
  · exact CA2_3_11I1R16H_sound
lemma CA2_3_11I1Singles_sound (u : Shape) (hu : u ∈ below (shape 2 3 11))
    (hd : designated (Equiv.refl (Fin 3)) 1 u) :
    (CA2_3_11I1Singles u).Encloses (homogeneousEntropy ((fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) u)) := by
  rw [A2_3_11_below] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 0 0 8) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 0 1 7) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 0 2 6) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 0 3 5) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 1 0 7) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 1 1 6) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 1 2 5) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 1 3 4) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 2 0 6) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 2 1 5) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 2 2 4) by decide +kernel) hd |>.elim
  · exact (show ¬ designated (Equiv.refl (Fin 3)) 1 (shape 2 3 3) by decide +kernel) hd |>.elim
lemma CA2_3_11I1Singleton_sound : CA2_3_11I1Singleton.Encloses
    (singletonEntropy (below (shape 2 3 11)) (fun u => (stageALaw (shape 2 3 11) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ))) := by
  exact contains_sound (singletonBall_sound (below (shape 2 3 11)) A2_3_11Law (fun u => (stageALaw (shape 2 3 11) u : ℝ)) (Equiv.refl (Fin 3)) 1
    CA2_3_11I1Singles (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) (fun u _ => A2_3_11Law_sound u) CA2_3_11I1Singles_sound) (by decide +kernel)
lemma CA2_3_11I1Group_sound : CA2_3_11I1Group.Encloses
    (groupedEntropy (below (shape 2 3 11)) (fun u => (stageALaw (shape 2 3 11) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ))) := by
  exact contains_sound (Ball.add_sound CA2_3_11I1Singleton_sound
    (finSumBall_sound 17 CA2_3_11I1ResidualEntropies _ CA2_3_11I1ResidualEntropies_sound)) (by decide +kernel)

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
lemma CA2_3_11I1_sound_oai : CA2_3_11I1H.Encloses (stageACapacity (shape 2 3 11) 1) := by
  have hb := contains_sound (Ball.add_sound CA2_3_11I1PairH_sound
    (Ball.neg_sound (Ball.mul_sound
      (by simpa only [Rat.cast_ofNat] using Ball.exact_sound 2) CA2_3_11I1Group_sound)))
    (show contains (.add CA2_3_11I1PairH (.neg (.mul (.exact 2) CA2_3_11I1Group))) CA2_3_11I1H = true by decide +kernel)
  unfold CA2_3_11I1PairValue at hb
  simpa only [stageACapacity, nativeCapacity,
    show (1 : Fin 3) ≠ 0 by decide, ite_false, if_false, sub_eq_add_neg] using hb

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_3_11I1_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_3_11I1_sound_oai
