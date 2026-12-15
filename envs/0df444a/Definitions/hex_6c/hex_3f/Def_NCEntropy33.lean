-- Prove2me | Definitions.hex_6c.hex_3f.Def_NCEntropy33
-- name    : NCEntropy33
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:11:41.946481+00:00
-- url     : https://prove2.me/theorems/6c3f6a1a-2e69-5ae2-8d20-e0951b2d6df9
-- title:
--   Recovering a permutation from membership predictions
-- statement:
--   Translating a Boolean membership function by a symmetric difference tests whether one position predicts its value. Choosing such positions gives a map between the two arrays. Bounding collisions and retaining one representative of each image point turns this map into a permutation. The prediction bounds extend to adaptively chosen subsets and control recovery in both directions.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.ShiftVariance, Noncomputability.ShiftGap, Noncomputability.ShiftSingleton, Noncomputability.ShiftPredicts.

import Definitions.hex_ad.hex_2b.Def_NCEntropy32
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Card

/- Noncomputability.ShiftVariance -/
section
/-! # Variance of a binary derivative under the symmetric-difference test -/

namespace Noncomputability.Sampling
open Finset
open scoped symmDiff

private theorem disagreement_count {T : Type} [Fintype T] (D : T → Bool) :
    (∑ s, ∑ t, miss (D s) (D t)) =
      2 * (∑ s, miss false (D s)) * ((Fintype.card T : ℝ) - ∑ s, miss false (D s)) := by
  have pair (x y : Bool) : miss x y =
      miss false x * (1 - miss false y) + (1 - miss false x) * miss false y := by
    cases x <;> cases y <;> simp [miss]
  have term (s t) := pair (D s) (D t)
  simp only [term, sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
  linarith

variable {n : ℕ}

private theorem derivative_test (f : Finset (Fin n) → Bool) (X S T : Finset (Fin n)) :
    miss (f S ^^ f (S ∆ X)) (f (S ∆ T) ^^ f (S ∆ T ∆ X)) ≤
      bad f S T + bad f (S ∆ X) T := by
  have cancel : ∀ a b t : Bool, ((a ^^ t) ^^ (b ^^ t)) = (a ^^ b) := by decide
  unfold bad
  split_ifs with h h'
  · rw [symmDiff_right_comm S T X, h.1, h'.1, cancel]
    simp [miss]
  all_goals unfold miss; split <;> norm_num

/-- A pair of unequal derivatives witnesses a failed test at one of the
two translated inputs. Counting ordered disagreements gives the variance. -/
theorem shift_variance (f : Finset (Fin n) → Bool) (X : Finset (Fin n)) :
    shifts f X * ((Fintype.card (Finset (Fin n)) : ℝ) - shifts f X) ≤ errors f := by
  let D (S : Finset (Fin n)) := f S ^^ f (S ∆ X)
  have weight : (∑ S, miss false (D S)) = shifts f X := by
    have bit (a b : Bool) : miss false (a ^^ b) = miss a b := by cases a <;> cases b <;> rfl
    simp only [D, bit, shifts]
  have row (S : Finset (Fin n)) :
      (∑ T, miss (D S) (D (S ∆ T))) = ∑ T, miss (D S) (D T) :=
    Equiv.sum_comp ((symmDiff_right_involutive S).toPerm _) (fun T => miss (D S) (D T))
  have shifted : (∑ S, ∑ T, bad f (S ∆ X) T) = errors f :=
    Equiv.sum_comp ((symmDiff_left_involutive X).toPerm _) (fun S => ∑ T, bad f S T)
  have bound : (∑ S, ∑ T, miss (D S) (D (S ∆ T))) ≤
      ∑ S, ∑ T, (bad f S T + bad f (S ∆ X) T) :=
    sum_le_sum fun S _ => sum_le_sum fun T _ => derivative_test f X S T
  simp only [row, sum_add_distrib, disagreement_count, weight, shifted] at bound
  unfold errors at *
  linarith only [bound]

end Noncomputability.Sampling
end

/- Noncomputability.ShiftGap -/
section
/-! # Large and small translation distances in the membership test -/
namespace Noncomputability.Sampling
open Finset
open scoped symmDiff

/-- Complementation changes a passing bit. -/
theorem complement_shifts {n : ℕ} (f : Finset (Fin n) → Bool) :
    let N := (Fintype.card (Finset (Fin n)) : ℝ)
    N^2 ≤ N * shifts f univ + errors f := by
  intro N
  have swap (S : Finset (Fin n)) : S ∆ univ = Sᶜ := by
    ext i
    simp [mem_symmDiff]
  have point (S T : Finset (Fin n)) : 1 ≤ miss (f S) (f (S ∆ univ)) + bad f S T := by
    rw [swap]
    unfold bad
    split
    · next h => rw [h.2.2]; cases f S <;> simp [miss]
    · unfold miss
      split <;> norm_num
  have h := sum_le_sum (s := univ) fun S _ => sum_le_sum (s := univ) fun T _ => point S T
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← mul_sum, pow_two, N, shifts, errors] using h

/-- In the low-error case no translation distance lies between one
third and two thirds. The full-set translation is on the large side. -/
theorem shift_gap {n : ℕ} (f : Finset (Fin n) → Bool)
    (variance : ∀ X, shifts f X * ((Fintype.card (Finset (Fin n)) : ℝ) - shifts f X) ≤ errors f)
    (low : 7 * errors f < (Fintype.card (Finset (Fin n)) : ℝ)^2) :
    let N := (Fintype.card (Finset (Fin n)) : ℝ)
    (∀ X, 3*shifts f X < N ∨ 2*N ≤ 3*shifts f X) ∧ 2*N ≤ 3*shifts f univ := by
  intro N
  constructor
  · intro X
    by_cases small : 3*shifts f X < N
    · exact Or.inl small
    right
    by_contra! h
    have prod := mul_nonneg (sub_nonneg.mpr (le_of_not_gt small)) (sub_nonneg.mpr h.le)
    nlinarith only [prod, variance X, low, sq_nonneg N]
  · by_contra! h
    have pos : 0 < N := by unfold N; positivity
    have t := mul_lt_mul_of_pos_left h pos
    nlinarith only [t, complement_shifts f, low, sq_nonneg N]

end Noncomputability.Sampling
end

/- Noncomputability.ShiftSingleton -/
section
/-! # Detecting a singleton by translating a Boolean function -/

namespace Noncomputability.Sampling
open Finset
open scoped symmDiff

variable {n : ℕ} (f : Finset (Fin n) → Bool)

/-- Split a shift into two translations. The intermediate set is
uniform as the starting set ranges over all subsets. -/
theorem shift_triangle (A B : Finset (Fin n)) :
    shifts f (A ∆ B) ≤ shifts f A + shifts f B := by
  have tri (x y z : Bool) : miss x z ≤ miss x y + miss y z := by
    cases x <;> cases y <;> cases z <;> simp [miss]
  let e : Equiv.Perm (Finset (Fin n)) :=
    ⟨(· ∆ A), (· ∆ A), symmDiff_left_involutive A, symmDiff_left_involutive A⟩
  unfold shifts
  rw [← Equiv.sum_comp e (fun S => miss (f S) (f (S ∆ B))), ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [← symmDiff_assoc]
  exact tri (f S) (f (S ∆ A)) (f (S ∆ A ∆ B))

/-- If the translated disagreement avoids the middle third, the small
shifts are closed under symmetric difference. They cannot contain every
singleton when the full shift is large. -/
theorem shift_singleton
    (gap : ∀ X, 3 * shifts f X < (Fintype.card (Finset (Fin n)) : ℝ) ∨
      2 * (Fintype.card (Finset (Fin n)) : ℝ) ≤ 3 * shifts f X)
    (large : 2 * (Fintype.card (Finset (Fin n)) : ℝ) ≤ 3 * shifts f univ) :
    ∃ i : Fin n, 2 * (Fintype.card (Finset (Fin n)) : ℝ) ≤ 3 * shifts f {i} := by
  by_contra no
  have small (X : Finset (Fin n)) :
      3 * shifts f X < (Fintype.card (Finset (Fin n)) : ℝ) := by
    induction X using Finset.induction_on with
    | empty =>
      have zero : shifts f ∅ = 0 := by
        change shifts f ⊥ = 0
        simp only [shifts, miss, symmDiff_bot, if_true, sum_const_zero]
      rw [zero, mul_zero]
      positivity
    | @insert i X hi ih =>
      have single := (gap {i}).resolve_right (fun h => no ⟨i,h⟩)
      have pair := shift_triangle f {i} X
      have disj : Disjoint ({i} : Finset (Fin n)) X := disjoint_singleton_left.mpr hi
      rw [disj.symmDiff_eq_sup, sup_eq_union, singleton_union] at pair
      exact (gap (insert i X)).resolve_right (by linarith only [single, ih, pair])
  linarith [small univ]

end Noncomputability.Sampling
end

/- Noncomputability.ShiftPredicts -/
section
/-! # A frequently changing singleton predicts a membership bit -/

noncomputable section
namespace Noncomputability.Sampling
open Finset
open scoped symmDiff

variable {n : ℕ} (f : Finset (Fin n) → Bool) (i : Fin n)

private def falsePositive (T : Finset (Fin n)) : ℝ :=
  if i ∉ T ∧ f T = true then 1 else 0

private theorem bad_nonnegative (S T : Finset (Fin n)) : 0 ≤ bad f S T := by
  unfold bad
  split <;> simp

private theorem miss_at_most (a b : Bool) : miss a b ≤ 1 := by
  unfold miss
  split <;> simp

/-- For a false positive T, toggling i leaves S ∩ T unchanged. A change
of the tested bit therefore forces at least one failed intersection test. -/
private theorem paired_intersections (T : Finset (Fin n)) (hi : i ∉ T) (ht : f T = true)
    (S : Finset (Fin n)) :
    miss (f S) (f (S ∆ {i})) ≤ bad f S T + bad f (S ∆ {i}) T := by
  have same : (S ∆ {i}) ∩ T = S ∩ T := by
    ext j
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [mem_symmDiff,h]
  have fail (R : Finset (Fin n)) (h : f (R ∩ T) ≠ f R) : bad f R T = 1 := by
    unfold bad
    rw [if_neg]
    intro ok
    exact h (by simpa [ht] using ok.2.1)
  by_cases h : f (S ∩ T) = f S
  · by_cases h' : f ((S ∆ {i}) ∩ T) = f (S ∆ {i})
    · rw [same] at h'
      rw [miss, if_pos (h.symm.trans h')]
      exact add_nonneg (bad_nonnegative f _ _) (bad_nonnegative f _ _)
    · rw [fail _ h']
      exact (miss_at_most _ _).trans (le_add_of_nonneg_left (bad_nonnegative f _ _))
  · rw [fail _ h]
    exact (miss_at_most _ _).trans (le_add_of_nonneg_right (bad_nonnegative f _ _))

private theorem count_positive
    (high : 2*(Fintype.card (Finset (Fin n)) : ℝ) ≤ 3*shifts f {i})
    (T : Finset (Fin n)) :
    (Fintype.card (Finset (Fin n)) : ℝ) * falsePositive f i T ≤
      3 * ∑ S, bad f S T := by
  unfold falsePositive
  split
  · next h =>
      rw [mul_one]
      have pair := sum_le_sum (s := univ) fun S _ => paired_intersections f i T h.1 h.2 S
      let e : Equiv.Perm (Finset (Fin n)) :=
        ⟨(· ∆ {i}), (· ∆ {i}), symmDiff_left_involutive _, symmDiff_left_involutive _⟩
      have perm : (∑ S, bad f (S ∆ {i}) T) = ∑ S, bad f S T :=
        Equiv.sum_comp e (fun S => bad f S T)
      rw [sum_add_distrib, perm] at pair
      unfold shifts at high
      linarith only [high, pair]
  · rw [mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun S _ => bad_nonnegative f S T)

/-- A false negative on T gives a false positive on its complement unless
the complement identity itself fails. -/
private theorem paired_complements (T S : Finset (Fin n)) :
    miss (f T) (decide (i ∈ T)) ≤
      falsePositive f i T + falsePositive f i Tᶜ + bad f T S := by
  by_cases h : f Tᶜ = !(f T)
  · refine le_add_of_le_of_nonneg ?_ (bad_nonnegative f T S)
    by_cases hi : i ∈ T <;> cases hf : f T <;> simp [falsePositive, miss, hi, h, hf]
  · have fail : bad f T S = 1 := if_neg (fun ok => h ok.2.2)
    rw [fail]
    refine (miss_at_most _ _).trans (le_add_of_nonneg_left ?_)
    unfold falsePositive
    split <;> split <;> positivity

/-- If the bit changes on at least two thirds of singleton shifts, the
membership prediction incurs at most seven times the pair-test error rate. -/
theorem shift_predicts
    (high : 2*(Fintype.card (Finset (Fin n)) : ℝ) ≤ 3*shifts f {i}) :
    (Fintype.card (Finset (Fin n)) : ℝ) * misses f i ≤ 7 * errors f := by
  have pos := sum_le_sum (s := univ) fun T _ => count_positive f i high T
  rw [← mul_sum, ← mul_sum, sum_comm] at pos
  have pair := sum_le_sum (s := univ) fun T _ =>
    sum_le_sum (s := univ) fun S _ => paired_complements f i T S
  let c : Equiv.Perm (Finset (Fin n)) := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  have perm : (∑ T, falsePositive f i Tᶜ) = ∑ T, falsePositive f i T :=
    Equiv.sum_comp c (falsePositive f i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, perm] at pair
  unfold misses errors
  linarith only [pos, pair]

end Noncomputability.Sampling
end
end

/- Noncomputability.Membership -/
section
/-! # Selecting one membership bit by translation distances -/

namespace Noncomputability.Sampling
open Finset
open scoped symmDiff

/-- The membership coordinate is fixed before the uniform mask is drawn.
The error is the probability that at least one of the three tests fails. -/
theorem membership_bit {n : ℕ} [NeZero n] (f : Finset (Fin n) → Bool) :
    let N := (Fintype.card (Finset (Fin n)) : ℝ)
    ∃ i : Fin n, misses f i / N ≤ 7 * (errors f / N^2) := by
  intro N
  have pos : 0 < N := by unfold N; positivity
  have select : ∃ i : Fin n, N * misses f i ≤ 7 * errors f := by
    by_cases low : 7 * errors f < N^2
    · obtain ⟨gap,large⟩ := shift_gap f (shift_variance f) low
      obtain ⟨i,high⟩ := shift_singleton f gap large
      exact ⟨i,shift_predicts f i high⟩
    · have bound : misses f 0 ≤ N := by
        calc
          _ ≤ ∑ _ : Finset (Fin n), (1:ℝ) := by
            refine sum_le_sum fun _ _ => ?_
            unfold miss
            split <;> norm_num
          _ = N := by simp [N]
      exact ⟨0,(mul_le_mul_of_nonneg_left bound pos.le).trans
        ((pow_two N).symm.le.trans (le_of_not_gt low))⟩
  obtain ⟨i,hi⟩ := select
  refine ⟨i,?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ pos (pow_pos pos 2)]
  calc
    _ = N * misses f i * N := by rw [pow_two, mul_comm N (misses f i), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hi pos.le

/-- An arbitrary weighting allows hit tests indexed by the realized
arrays, the revealed subset and a position outside that subset. -/
theorem membership_selection {n : ℕ} [NeZero n] {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (pos : ∀ ω, 0 ≤ p ω) (f : Ω → Finset (Fin n) → Bool) :
    let N := (Fintype.card (Finset (Fin n)) : ℝ)
    ∃ j : Ω → Fin n,
      (∑ ω, p ω * (misses (f ω) (j ω) / N)) ≤ 7 * ∑ ω, p ω * (errors (f ω) / N^2) := by
  intro N
  choose j hj using fun ω => membership_bit (f ω)
  refine ⟨j,?_⟩
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm 7]
  exact mul_le_mul_of_nonneg_left (hj ω) (pos ω)

end Noncomputability.Sampling
end

/- Noncomputability.SelectHits -/
section
/-! # Assigning one target coordinate to each hit function -/

namespace Noncomputability.Sampling
open Finset

variable {b n : ℕ}

/-- A selected source that is neither revealed nor hit incurs a
disagreement with its chosen membership bit. -/
private theorem uncovered (A : Finset (Fin n)) (f : Hit b n) (j : Routing b n)
    (z : Arrays b n) (S : Finset (Fin n)) :
    (((sources (j z) S ∩ Aᶜ) \ hits A f z S).card : ℝ) ≤
      ∑ i ∈ Aᶜ, miss (f z i S) (decide (j z i ∈ S)) := by
  let U := (sources (j z) S ∩ Aᶜ) \ hits A f z S
  have sub : U ⊆ Aᶜ := fun _ hi => (mem_inter.mp (mem_sdiff.mp hi).1).2
  have cost (i) (hi : i ∈ U) : miss (f z i S) (decide (j z i ∈ S)) = 1 := by
    have src := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hi).1).1).2
    have no : f z i S ≠ true := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi,h⟩)
    simp [miss, src, no]
  calc
    _ = ∑ i ∈ U, miss (f z i S) (decide (j z i ∈ S)) := by
      rw [sum_congr rfl cost, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold miss; split <;> simp)

/-- The routing depends on the realized arrays but is fixed before the
fresh set is sampled. The estimate also covers the empty array. -/
theorem select_hits (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (A : Finset (Fin n)) (f : Hit b n) :
    ∃ j : Routing b n, (∑ t : Arrays b n × Finset (Fin n), fresh q n t *
      ((((sources (j t.1) t.2 ∩ Aᶜ) \ hits A f t.1 t.2).card : ℝ) * b)) ≤ 7 * testCost q A f := by
  let N := (Fintype.card (Finset (Fin n)) : ℝ)
  have pick (z) (i : Fin n) : ∃ y : Fin n,
      misses (f z i) y / N ≤ 7 * (errors (f z i) / N^2) := by
    haveI : NeZero n := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
    exact membership_bit (f z i)
  choose j hj using pick
  refine ⟨j, ?_⟩
  rw [Fintype.sum_prod_type, testCost, mul_sum]
  refine sum_le_sum fun z _ => ?_
  calc
    _ ≤ ∑ S, q z / N * ((∑ i ∈ Aᶜ, miss (f z i S) (decide (j z i ∈ S))) * (b : ℝ)) := by
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (uncovered A f j z S) (by positivity)) ?_
      exact div_nonneg (pos z) (by positivity)
    _ = q z * ∑ i ∈ Aᶜ, (b : ℝ) * (misses (f z i) (j z i) / N) := by
      rw [← mul_sum, ← sum_mul, sum_comm]
      simp only [misses, ← mul_sum, ← sum_div]
      ring
    _ ≤ _ := by
      rw [mul_left_comm 7]
      refine mul_le_mul_of_nonneg_left ?_ (pos z)
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm 7]
      exact mul_le_mul_of_nonneg_left (hj z i) (by positivity)

end Noncomputability.Sampling
end

/- Noncomputability.RemoveRevealed -/
section
/-! # Removing a revealed part of an array from the conditioning data -/

namespace Noncomputability.Sampling
open Survival Finset

/-- To estimate a tuple supported outside A, compare two predictors. The
one with the complement of A needs only the requested indices. The one
with A can use the predictor for H and supply the missing coordinates. -/
theorem remove_revealed {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1) (X : Ω → Rows b n)
    (Z : Ω → I) (A : Finset (Fin n)) (J H : Ω → Finset (Fin n))
    (sub : ∀ u, J u ⊆ Aᶜ) :
    let left := fun u => retain (X u) A
    let right := fun u => retain (X u) Aᶜ
    given w (fun u => retain (X u) (J u)) Z ≤
      given w left Z + given w right Z - given w (fun u => (left u,right u)) Z +
      given w (fun u => retain (X u) (H u)) (fun u => (Z u,left u)) +
      (∑ u, w u * (((J u \ H u).card : ℝ) * b)) + 3*n := by
  intro left right
  let Y := fun u => retain (X u) (J u)
  let W := fun u => (Z u,left u)
  have indices := mask_bits w pos one J
  have fromRight := given_le w pos one Y (fun u => (Z u,right u)) J Z
    (fun _ _ e => (Prod.mk.inj e).1) (by
      intro u v e h
      unfold Y
      rw [h]
      exact retain_subset_eq _ _ _ _ _ (sub v) (sub v) (Prod.mk.inj e).2)
  have fromLeft := given_patch w pos one X J H (fun u => (W u,J u)) W
    (fun _ _ e => (Prod.mk.inj e).1) (fun _ _ e => (Prod.mk.inj e).2)
  linarith only [two_predictors w pos one Y left right Z, fromRight, fromLeft,
    given_bits w pos one J Z, forget_aux w pos one Y W J, indices]

end Noncomputability.Sampling
end

/- Noncomputability.PairRoutings -/
section
/-! # Combining two partial predictions on complementary source sets -/

namespace Noncomputability.Sampling
open Finset

/-- A set and its complement have combined cost at most twice the mean
for some fixed choice of the set. Select the routing on each half before
the fresh subset is sampled. The receiver needs no additional mask. -/
theorem pair_routings {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (c : Finset (Fin n) → ℝ) (L : ℝ)
    (avg : (∑ A, c A) ≤ (Fintype.card (Finset (Fin n)) : ℝ)*L)
    (part : ∀ A : Finset (Fin n), ∃ j : Routing b n,
      given (fresh q n) (fun t => retain t.1.1 (sources (j t.1) t.2 ∩ Aᶜ))
        (fun t => (retain t.1.2 t.2,t.2)) ≤ c A + 3*n) :
    ∃ j : Routing b n, Predicts q j (2*L + 6*n) := by
  let e : Equiv.Perm (Finset (Fin n)) := ⟨fun A => Aᶜ, fun A => Aᶜ, compl_compl, compl_compl⟩
  have mean : (∑ A, (c A + c Aᶜ)) ≤ ∑ _ : Finset (Fin n), 2*L := by
    have same : (∑ A, c Aᶜ) = ∑ A, c A := Equiv.sum_comp e c
    rw [sum_add_distrib, same, sum_const, card_univ, nsmul_eq_mul]
    linarith only [avg]
  obtain ⟨A, _, cost⟩ := exists_le_of_sum_le univ_nonempty mean
  obtain ⟨j, h⟩ := part A
  obtain ⟨k, h'⟩ := part Aᶜ
  let route : Routing b n := fun z i => if i ∈ A then k z i else j z i
  have split (z S) : sources (route z) S =
      (sources (j z) S ∩ Aᶜ) ∪ (sources (k z) S ∩ Aᶜᶜ) := by
    ext i
    by_cases hi : i ∈ A <;> simp [sources, route, hi]
  obtain ⟨nonneg, mass⟩ := fresh_probability q pos one n
  refine ⟨route, ?_⟩
  unfold Predicts
  simp_rw [split]
  refine (given_union (fresh q n) nonneg mass (fun t => t.1.1)
    (fun t => sources (j t.1) t.2 ∩ Aᶜ) (fun t => sources (k t.1) t.2 ∩ Aᶜᶜ)
    (fun t => (retain t.1.2 t.2,t.2))).trans ((add_le_add h h').trans ?_)
  linarith only [cost]

end Noncomputability.Sampling
end

/- Noncomputability.MaskPairBits -/
section
/-! # Entropy of an observed tuple together with its index set -/

namespace Noncomputability.Sampling
open Control Survival

theorem mask_pair_bits {b n : ℕ} {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1)
    (Y : Ω → Rows b n) (S : Ω → Finset (Fin n)) :
    bits (law w (fun ω => (retain (Y ω) (S ω),S ω))) ≤
      (n : ℝ) + ∑ ω, w ω * ((S ω).card * (b : ℝ)) := by
  let R (ω) := retain (Y ω) (S ω)
  have swap := determined_bits w pos one (fun ω => (R ω,S ω)) (fun ω => (S ω,R ω))
    (fun _ _ h => congrArg Prod.swap h)
  have width := given_width w pos one Y S S (fun _ _ h => h)
  exact swap.trans ((sub_le_iff_le_add'.mp width).trans
    (add_le_add_left (mask_bits w pos one S) _))

end Noncomputability.Sampling
end

/- Noncomputability.MaskOverlap -/
section
/-! # Conditional information shared by two complementary observations -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped symmDiff

variable {Ω : Type} [Fintype Ω] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1)

include pos one

/-- Given the masks and the values on S, only the portion of A outside
S contributes to the conditional entropy. -/
theorem given_unseen {C : Type} [Fintype C] [DecidableEq C] (Y : Ω → Rows b n)
    (S A : Ω → Finset (Fin n)) (W : Ω → C)
    (hs : ∀ u v, W u = W v → S u = S v)
    (ha : ∀ u v, W u = W v → A u = A v)
    (seen : ∀ u v, W u = W v → retain (Y u) (S u) = retain (Y v) (S v)) :
    given w (fun u => retain (Y u) (A u)) W ≤
      ∑ u, w u * ((A u \ S u).card * (b : ℝ)) := by
  let T (u) := A u \ S u
  have fixed (u v) (e : W u = W v) : T u = T v := by
    unfold T
    rw [hs u v e, ha u v e]
  refine le_trans ?_ (given_width w pos one Y T W fixed)
  apply given_le w pos one
  · exact fun _ _ e => e
  intro u v e h
  have sub (i) : A i ⊆ S i ∪ T i := by
    intro j hj
    by_cases h' : j ∈ S i
    · exact mem_union_left _ h'
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h'⟩)
  rw [ha u v e]
  exact retain_subset_eq _ _ _ _ _ (ha u v e ▸ sub u) (sub v)
    (retain_union_eq _ _ _ _ _ _ (seen u v e) h)

omit pos one in
private theorem partition (S A : Finset (Fin n)) :
    let B := A ∆ Sᶜ
    S ∪ (A ∪ B) = univ ∧ S.card + ((A \ S).card + (B \ S).card) = n := by
  intro B
  have disj : Disjoint (A \ S) (B \ S) := by
    rw [disjoint_left]
    intro i hi
    obtain ⟨ha,hs⟩ := mem_sdiff.mp hi
    simp [B, mem_symmDiff, ha, hs]
  have full : S ∪ ((A \ S) ∪ (B \ S)) = univ := by
    ext i
    by_cases hs : i ∈ S <;> by_cases ha : i ∈ A <;> simp [B, mem_symmDiff, hs, ha]
  constructor
  · ext i
    by_cases hs : i ∈ S <;> by_cases ha : i ∈ A <;> simp [B, mem_symmDiff, hs, ha]
  · have separate : Disjoint S ((A \ S) ∪ (B \ S)) :=
      disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩
    rw [← card_union_of_disjoint disj, ← card_union_of_disjoint separate,
      full, card_univ, Fintype.card_fin]

/-- The two observations agree on S and cover its complement without
overlap. Their conditional mutual information costs at most the entropy
deficit of Y and the description of the two masks. -/
theorem mask_overlap (Y : Ω → Rows b n) (S A : Ω → Finset (Fin n)) :
    let B := fun u => A u ∆ (S u)ᶜ
    let W := fun u => ((retain (Y u) (S u), S u), A u)
    let L := fun u => retain (Y u) (A u)
    let R := fun u => retain (Y u) (B u)
    given w L W + given w R W - given w (fun u => (L u,R u)) W ≤
      ((n : ℝ)*b - bits (law w Y)) + 2*n := by
  intro B W L R
  have hs (u v) (e : W u = W v) : S u = S v := (Prod.mk.inj (Prod.mk.inj e).1).2
  have ha (u v) (e : W u = W v) : A u = A v := (Prod.mk.inj e).2
  have hb (u v) (e : W u = W v) : B u = B v := by
    unfold B
    rw [ha u v e, hs u v e]
  have seen (u v) (e : W u = W v) : retain (Y u) (S u) = retain (Y v) (S v) :=
    (Prod.mk.inj (Prod.mk.inj e).1).1
  have left := given_unseen w pos one Y S A W hs ha seen
  have right := given_unseen w pos one Y S B W hs hb seen
  have cover := cover_bits w pos one Y S A B W (fun u => (partition (S u) (A u)).1) seen
  have side := (observed_pair w pos one (fun u => (retain (Y u) (S u), S u)) A).trans
    (add_le_add (mask_pair_bits w pos one Y S) (mask_bits w pos one A))
  have total :
      (∑ u, w u * ((S u).card * (b : ℝ))) +
      ((∑ u, w u * ((A u \ S u).card * (b : ℝ))) +
       (∑ u, w u * ((B u \ S u).card * (b : ℝ)))) = (n : ℝ) * b := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    have count (u) : ((S u).card : ℝ) + ((A u \ S u).card + ((B u \ S u).card : ℝ)) = n := by
      exact_mod_cast (partition (S u) (A u)).2
    simp_rw [← mul_add, ← add_mul, count, ← sum_mul, one, one_mul]
  change bits (law w W) ≤ _ at side
  change bits (law w Y) ≤ bits (law w W) + given w (fun u => (L u,R u)) W at cover
  change given w L W ≤ _ at left
  change given w R W ≤ _ at right
  linarith only [left, right, cover, side, total]

end Noncomputability.Sampling
end

/- Noncomputability.OverlapPrediction -/
section
/-! # Predicting the part shared by two samples -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped symmDiff
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

/-- Two masks agree on S and are complementary off S. The first array
need only be predictable on the sources of each separate mask. No
independence of the two predictors is needed. -/
theorem overlap_prediction {Ω : Type} [Fintype Ω] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (X Y : Ω → Rows b n) (j : Ω → Fin n → Fin n)
    (S A : Ω → Finset (Fin n)) (L : ℝ) :
    let B := fun u => A u ∆ (S u)ᶜ
    let predict := fun (T : Ω → Finset (Fin n)) =>
      given w (fun u => retain (X u) (sources (j u) (T u)))
        (fun u => (retain (Y u) (T u),T u)) ≤ L
    predict A → predict B →
      given w (fun u => retain (X u) (sources (j u) (S u ∩ A u)))
        (fun u => ((retain (Y u) (S u),S u),A u)) ≤
        ((n : ℝ)*b - bits (law w Y)) + 4*n + 2*L := by
  intro B predict left right
  let W := fun u => ((retain (Y u) (S u),S u),A u)
  let H := fun u => sources (j u) (S u ∩ A u)
  let U := fun u => retain (X u) (H u)
  let out := fun (T : Ω → Finset (Fin n)) u => retain (Y u) (T u)
  have ha (u v) (h : W u = W v) : A u = A v := (Prod.mk.inj h).2
  have hb (u v) (h : W u = W v) : B u = B v := by
    unfold B
    rw [ha u v h, (Prod.mk.inj (Prod.mk.inj h).1).2]
  have use (T : Ω → Finset (Fin n)) (h : predict T)
      (visible : ∀ u v, W u = W v → T u = T v)
      (sub : ∀ u, S u ∩ A u ⊆ T u) :
      given w U (fun u => (W u,out T u)) ≤ (n : ℝ) + L := by
    refine le_trans (given_slice w pos one X H (fun u => sources (j u) (T u))
      (fun u => (W u,out T u)) (fun u => (out T u,T u)) ?_ ?_) (add_le_add le_rfl h)
    · intro u v eq
      exact Prod.ext (Prod.mk.inj eq).2 (visible u v (Prod.mk.inj eq).1)
    · intro u i hi
      exact mem_filter.mpr ⟨mem_univ _, sub u (mem_filter.mp hi).2⟩
  have subB (u) : S u ∩ A u ⊆ B u := by
    intro i hi
    obtain ⟨hs,ha'⟩ := mem_inter.mp hi
    simp [B, mem_symmDiff, hs, ha']
  have hi := two_predictors w pos one U (out A) (out B) W
  have cost := mask_overlap w pos one Y S A
  have l := use A left ha (fun _ => inter_subset_right)
  have r := use B right hb subB
  exact (hi.trans (add_le_add (add_le_add cost l) r)).trans_eq (by ring)

end Noncomputability.Sampling
end

/- Noncomputability.PredictFlexible -/
section
/-! # From prediction on uniform sets to prediction on adaptive sets -/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped symmDiff
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

/-- Fix a routing rule before introducing the adaptive set. A fresh
sample and its translate agree on the desired set. Applying the same
argument to their complements recovers both parts of the target. -/
theorem predict_flexible {b n : ℕ} {q : Arrays b n → ℝ} {j : Routing b n} {L : ℝ}
    (h : Predicts q j L) :
    Flexible q j (4*L + 2*((n : ℝ)*b - bits (law q Prod.snd)) + 9*n) := by
  intro Ω _ w z pos one hz S
  let P := fresh w n
  obtain ⟨pp,po⟩ := fresh_probability w pos one n
  let X := fun t : Ω × Finset (Fin n) => (z t.1).1
  let Y := fun t : Ω × Finset (Fin n) => (z t.1).2
  let J := fun t : Ω × Finset (Fin n) => j (z t.1)
  let D := fun t : Ω × Finset (Fin n) => S t.1
  let A := fun t : Ω × Finset (Fin n) => t.2
  let U := fun t => (retain (Y t) (D t),D t)
  let W := fun t => (U t,A t)
  let d := (n : ℝ)*b - bits (law q Prod.snd)
  have marginal : law P Y = law q Prod.snd := by
    rw [← hz, observe_twice]
    exact fresh_marginal (n := n) w (fun ω => (z ω).2)
  have part (e : Equiv.Perm (Finset (Fin n))) :
      given P (fun t => retain (X t) (sources (J t) (D t ∩ e (A t)))) W ≤
        d + 4*n + 2*L := by
    let R := fun t => e (A t)
    let V := fun t => (U t,R t)
    let flip := fun u => ((symmDiff_left_involutive (S u)ᶜ).toPerm _)
    have half := overlap_prediction P pp po X Y J D R L
      (fresh_prediction h w z hz (fun _ => e))
      (fresh_prediction h w z hz (fun u => e.trans (flip u)))
    rw [marginal] at half
    refine le_trans (given_le P pp po _ W _ V ?_ ?_) half
    · intro u v eq
      exact Prod.ext (Prod.mk.inj eq).1 (congrArg e (Prod.mk.inj eq).2)
    · exact fun _ _ _ eq => eq
  let c : Equiv.Perm (Finset (Fin n)) := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  let T := fun t => sources (J t) (D t ∩ A t)
  let R := fun t => sources (J t) (D t ∩ (A t)ᶜ)
  have merge (t) : T t ∪ R t = sources (J t) (D t) := by
    ext i
    by_cases hi : J t i ∈ A t <;> simp [T,R,sources,hi]
  have both := (given_union P pp po X T R W).trans
    (add_le_add (part (Equiv.refl _)) (part c))
  simp_rw [merge] at both
  rw [← fresh_given w n (fun u => retain (z u).1 (sources (j (z u)) (S u)))
    (fun u => (retain (z u).2 (S u),S u))]
  refine (forget_aux P pp po _ U A).trans ((add_le_add both (mask_bits P pp po A)).trans_eq ?_)
  unfold d
  ring

end Noncomputability.Sampling
end

/- Noncomputability.CollisionCost -/
section
/-! # Bounding the cost of collisions in the routing map -/

namespace Noncomputability.Sampling
open Control Finset

/-- Reporting the image of the routing map makes every source word
a prediction target. Encoding the image mask costs at most n extra bits. -/
theorem collision_cost {b n : ℕ} {q : Arrays b n → ℝ} {j : Routing b n} {F : ℝ}
    (h : Flexible q j F) {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1) (z : Ω → Arrays b n)
    (hz : law w z = q) (T : Ω → Finset (Fin n))
    (cnt : ∀ ω, (T ω).card + (univ.image (j (z ω))).card ≤ n) :
    (∑ ω, w ω * ((T ω).card * (b : ℝ))) ≤
      ((n : ℝ)*b - bits (law q Prod.fst)) + n + F := by
  let S (ω) := univ.image (j (z ω))
  let W (ω) := (retain (z ω).2 (S ω),S ω)
  let X (ω) := (z ω).1
  have full (ω) : retain (z ω).1 (sources (j (z ω)) (S ω)) = X ω := by
    funext i
    have mem : j (z ω) i ∈ S ω := mem_image_of_mem _ (mem_univ i)
    simp [retain, sources, X, mem]
  have predict : given w X W ≤ F := by
    have bound := h Ω w z pos one hz S
    simp_rw [full] at bound
    exact bound
  have marginal : law w X = law q Prod.fst := by
    rw [← hz, observe_twice]
  have recover := recover_bits w pos one X X W (fun _ _ _ eq => eq)
  rw [marginal] at recover
  have width : bits (law w W) ≤ (n : ℝ) + ∑ ω, w ω * ((S ω).card * (b : ℝ)) :=
    mask_pair_bits w pos one (fun ω => (z ω).2) S
  have total : (∑ ω, w ω * ((T ω).card * (b : ℝ))) +
      (∑ ω, w ω * ((S ω).card * (b : ℝ))) ≤ (n : ℝ)*b := by
    calc
      _ ≤ ∑ ω, w ω * ((n : ℝ)*b) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun ω _ => ?_
        rw [← mul_add, ← add_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (pos ω)
        exact_mod_cast (show (T ω).card + (S ω).card ≤ n from cnt ω)
      _ = _ := by rw [← sum_mul, one, one_mul]
  linarith only [predict, recover, width, total]

end Noncomputability.Sampling
end

/- Noncomputability.RepairMap -/
section
/-! # Repairing an index map by retaining one representative per image point -/

namespace Noncomputability.Sampling
open Finset

/-- One permutation suffices for every selected set, with at most one
extra source for each index missing from the image of the original map. -/
theorem repair_map {n : ℕ} (j : Fin n → Fin n) :
    ∃ π : Equiv.Perm (Fin n), ∀ S : Finset (Fin n),
      ((S.image π.symm) \ (univ.filter (fun i => j i ∈ S))).card + (univ.image j).card ≤ n := by
  let R := univ.image j
  have preimage (y : ↥R) : ∃ x, j x = y.val := by
    obtain ⟨x,_,h⟩ := mem_image.mp y.property
    exact ⟨x,h⟩
  choose r hr using preimage
  have inj : Function.Injective r := by
    intro y z h
    exact Subtype.ext ((hr y).symm.trans ((congrArg j h).trans (hr z)))
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair r Subtype.val inj Subtype.val_injective
  have agree (y : Fin n) (hy : y ∈ R) : j (π.symm y) = y := by
    have e : π.symm y = r ⟨y,hy⟩ := π.symm_apply_eq.mpr (hπ ⟨y,hy⟩).symm
    exact (congrArg j e).trans (hr ⟨y,hy⟩)
  refine ⟨π, fun S => ?_⟩
  let extra := S.image π.symm \ univ.filter (fun i => j i ∈ S)
  have disj : Disjoint extra (R.image π.symm) := by
    refine disjoint_left.mpr fun x hx hR => ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hR
    obtain ⟨hS,hnot⟩ := mem_sdiff.mp hx
    obtain ⟨z,hz,eq⟩ := mem_image.mp hS
    exact hnot (mem_filter.mpr ⟨mem_univ _, by rw [agree y hy, ← π.symm.injective eq]; exact hz⟩)
  have size := card_le_univ (extra ∪ R.image π.symm)
  rw [card_union_of_disjoint disj, card_image_of_injective _ π.symm.injective,
    Fintype.card_fin] at size
  exact size

end Noncomputability.Sampling
end

/- Noncomputability.ReverseMatch -/
section
/-! # Reversing a match of equal-size subtuples

The conditional entropies in the two directions have the same joint
term. The retained right subtuple and the omitted left subtuple together
cost at most the width of one array, besides the two masks.
-/

namespace Noncomputability.Sampling
open Survival Control Finset

variable {Ω : Type} [Fintype Ω] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1)

include pos one in
private theorem match_entropy (X : Ω → Rows b n) (T S : Ω → Finset (Fin n))
    (R : Ω → Rows b n) :
    let L := fun ω => retain (X ω) (T ω)
    let U := fun ω => retain (X ω) (T ω)ᶜ
    let M := fun ω => (T ω,S ω)
    let LM := fun ω => (L ω,M ω)
    let RM := fun ω => (R ω,M ω)
    given w R LM + bits (law w X) ≤
      given w L RM + bits (law w M) + given w R M + given w U LM := by
  intro L U M LM RM
  have pair := determined_bits w pos one (fun ω => (LM ω,R ω)) (fun ω => (RM ω,L ω))
    (by
      intro u v h
      obtain ⟨hr,hl⟩ := Prod.mk.inj h
      obtain ⟨he,hm⟩ := Prod.mk.inj hr
      exact Prod.ext (Prod.ext hl hm) he)
  have flip := determined_bits w pos one RM (fun ω => (M ω,R ω)) (by
    intro u v h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have recover := determined_bits w pos one X (fun ω => (LM ω,U ω)) (by
    intro u v h
    obtain ⟨hl,hu⟩ := Prod.mk.inj h
    have both := retain_union_eq (X u) (X v) (T u) (T u)ᶜ (T v) (T v)ᶜ
      (Prod.mk.inj hl).1 hu
    simpa [retain, funext_iff] using both)
  unfold given
  linarith only [pair, flip, recover]

include pos one in
/-- The masks may depend on the entire sample. Only their pointwise
cardinalities must agree. -/
theorem reverse_match (X Y : Ω → Rows b n) (T S : Ω → Finset (Fin n))
    (equi : ∀ ω, (T ω).card = (S ω).card) :
    let L := fun ω => retain (X ω) (T ω)
    let R := fun ω => retain (Y ω) (S ω)
    given w R (fun ω => (L ω,T ω,S ω)) ≤
      given w L (fun ω => (R ω,T ω,S ω)) + ((n : ℝ)*b - bits (law w X)) + 2*n := by
  intro L R
  have masks := (observed_pair w pos one T S).trans
    (add_le_add (mask_bits w pos one T) (mask_bits w pos one S))
  have right := given_width w pos one Y S (fun ω => (T ω,S ω))
    (fun _ _ h => (Prod.mk.inj h).2)
  have omitted := given_width w pos one X (fun ω => (T ω)ᶜ) (fun ω => (L ω,T ω,S ω))
    (fun _ _ h => congrArg (·ᶜ) (Prod.mk.inj (Prod.mk.inj h).2).1)
  have size (ω) : ((S ω).card : ℝ) + (T ω)ᶜ.card = n := by
    rw [← Nat.cast_add, ← equi, card_add_card_compl, Fintype.card_fin]
  have widths := add_le_add right omitted
  simp only [← sum_add_distrib, ← mul_add, ← add_mul, size, ← sum_mul, one, one_mul] at widths
  linarith only [match_entropy w pos one X T S R, masks, widths]

end Noncomputability.Sampling
end

/- Noncomputability.FlexibleMatch -/
section
/-! # Collision repair and the two directions of the matching estimate -/

namespace Noncomputability.Sampling
open Control Survival Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Repair each map just once, before the extension of the array law
and the sampled set are supplied. The cost of the new source words is
bounded using prediction on the image of the original map. -/
theorem flexible_match {b n : ℕ} {q : Arrays b n → ℝ} {j : Routing b n} {F : ℝ}
    (h : Flexible q j F) :
    Matched q (4*F + 3*((n : ℝ)*b - bits (law q Prod.fst)) + 6*n) := by
  choose π repair using fun a => repair_map (j a)
  refine ⟨π,?_⟩
  intro Ω _ w z pos one hz S T L R
  let A := fun u => sources (j (z u)) (S u)
  let X := fun u => (z u).1
  let Y := fun u => (z u).2
  let W := fun u => (R u,T u,S u)
  let Z := fun u => (R u,S u)
  have patch := given_patch w pos one X T A W Z
    (fun _ _ e => Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2)
    (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1)
  have fix := collision_cost h w pos one z hz (fun u => T u \ A u)
    (fun u => repair (z u) (S u))
  have forward : given w L W ≤ F +
      ((n : ℝ) + (((n : ℝ)*b - bits (law q Prod.fst)) + n + F)) :=
    patch.trans (add_le_add (h Ω w z pos one hz S) (add_le_add le_rfl fix))
  have equi (u) : (T u).card = (S u).card :=
    card_image_of_injective _ (π (z u)).symm.injective
  have back := reverse_match w pos one X Y T S equi
  have xlaw : law w X = law q Prod.fst := by rw [← hz, observe_twice]
  rw [xlaw] at back
  change given w R (fun u => (L u,T u,S u)) ≤ given w L W + _ + _ at back
  change given w L W + given w R (fun u => (L u,T u,S u)) ≤ _
  linarith only [back,forward]

end Noncomputability.Sampling
end

/- Noncomputability.MatchPrediction -/
section
/-! # Appendix A from (A5) to (A1) -/

namespace Noncomputability.Sampling
open Control Survival Finset

/-- Uniform prediction suffices. The same permutation works on every
extension of the law of the two arrays. -/
theorem match_prediction {b n : ℕ} {q : Arrays b n → ℝ} {j : Routing b n} {L : ℝ}
    (h : Predicts q j L) :
    Matched q (16*L + 3*((n : ℝ)*b - bits (law q Prod.fst)) +
      8*((n : ℝ)*b - bits (law q Prod.snd)) + 42*n) := by
  have repair := flexible_match (predict_flexible h)
  convert repair using 1
  ring

theorem sampling_scale (a u p err : ℝ) (ha : 0 ≤ a) (hu : 0 < u) (hu1 : a + u ≤ 1)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ err) :
    err ≤ err / (u * min p (1-p)) := by
  have low : 0 < min p (1-p) := lt_min hp (sub_pos.mpr hp1)
  have high : u * min p (1-p) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) low.le
    exact this.trans (by rw [one_mul]; exact (min_le_left _ _).trans hp1.le)
  exact (le_div_iff₀ (mul_pos hu low)).mpr (mul_le_of_le_one_right he high)

/-- The scale of the error is unchanged when uniform prediction is
upgraded to a matching for arbitrary data-dependent samples. -/
theorem adaptive_of_prediction {K : ℝ} (predict : UniformPrediction K) :
    Adaptive (16*K + 53) := by
  intro b n q a u p err even ha hu hu1 hp hp1 hn tests
  obtain ⟨j,h⟩ := predict q a u p err even ha hu hu1 hp hp1 hn tests
  obtain ⟨π,ok⟩ := match_prediction h
  refine ⟨π,?_⟩
  intro Ω _ w z pos one hz S T X Y
  refine (ok Ω w z pos one hz S).trans ?_
  have scale := sampling_scale a u p err ha hu hu1 hp hp1
    ((Nat.cast_nonneg _).trans hn)
  have split : (16*K+53) * err / (u * min p (1-p)) =
      16*(K * err / (u * min p (1-p))) + 53*(err / (u * min p (1-p))) := by ring
  rw [split]
  linarith only [tests.2.2.1, tests.2.2.2.1, hn, scale]

end Noncomputability.Sampling
end

/- Noncomputability.HitPrediction -/
section
/-! # Turning the hit estimates into a single adaptive matching -/

namespace Noncomputability.Sampling
open Control Survival Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- The revealed set and its complement give two partial routings.
An averaging argument chooses one split for the law of the arrays. -/
theorem predict_from_hits {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (f : Finset (Fin n) → Hit b n) (L : ℝ)
    (avg : (∑ A, hitCost q A (f A)) ≤ (Fintype.card (Finset (Fin n)) : ℝ)*L) :
    ∃ j : Routing b n, Predicts q j (2*L + 6*n) := by
  refine pair_routings q pos one (fun A => hitCost q A (f A)) L avg ?_
  intro A
  obtain ⟨j,sel⟩ := select_hits q pos A (f A)
  obtain ⟨pp,po⟩ := fresh_probability q pos one n
  refine ⟨j,?_⟩
  have use := remove_revealed (fresh q n) pp po (fun t => t.1.1)
    (fun t => (retain t.1.2 t.2,t.2)) A (fun t => sources (j t.1) t.2 ∩ Aᶜ)
    (fun t => hits A (f A) t.1 t.2) (fun _ => inter_subset_right)
  exact use.trans (add_le_add (add_le_add le_rfl sel) le_rfl)

theorem prediction_of_hit_estimate {K : ℝ} (h : HitEstimate K) :
    UniformPrediction (2*K + 6) := by
  intro b n q a u p err even ha hu hu1 hp hp1 hn tests
  obtain ⟨f,hf⟩ := h q a u p err even ha hu hu1 hp hp1 hn tests
  obtain ⟨j,pred⟩ := predict_from_hits q tests.1 tests.2.1 f _ hf
  have scale := sampling_scale a u p err ha hu hu1 hp hp1 ((Nat.cast_nonneg _).trans hn)
  refine ⟨j,le_trans pred ?_⟩
  calc
    _ ≤ 2 * (K * err / (u * min p (1-p))) + 6 * (err / (u * min p (1-p))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hn.trans scale) (by norm_num))
    _ = _ := by ring

theorem adaptive_of_hit_estimate {K : ℝ} (h : HitEstimate K) : Adaptive (32*K + 149) := by
  rw [show 32*K + 149 = 16*(2*K+6) + 53 by ring]
  exact adaptive_of_prediction (prediction_of_hit_estimate h)

end Noncomputability.Sampling
end

/- Noncomputability.CellPrediction -/
section
/-! # Recovering a permutation from averaged estimates on the cells -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (f : Masks n → Hit b n) (L : ℝ) (hn : (n : ℝ) ≤ L)
    (dx : (n : ℝ)*b - bits (law q Prod.fst) ≤ L) (bounds : CellBounds q f L)

include pos one hn dx bounds

/-- Average over the revealed subset. The two independent test masks
contribute exactly the square in the denominator of the error. -/
theorem hit_errors :
    (∑ A, testCost q A (f A)) ≤ 620 * (Fintype.card (Masks n) * L) := by
  let M := (Fintype.card (Frame n) : ℝ) * L
  have nn (r) : 0 ≤ trialMass q r := by
    unfold trialMass
    split
    · exact le_rfl
    · exact mul_nonneg (pos _) (by positivity)
  have count := cell_tests (trialMass q) nn (trialHit f)
    (fun c => ∑ t : Frame n, budget b c t) M (10*M)
    (fun c => by rw [cell_volume]; exact (bounds.2 c).2.1)
    (fun c d hd => by
      rw [cell_intersection]
      exact found_overlap q pos one f L hn dx bounds c d hd)
    (cell_mass q one)
  rw [test_sum] at count
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Masks n) : ℝ)^2 by positivity)
  refine count.trans_eq ?_
  unfold M
  rw [frame_card]
  ring

/-- The same hit estimates suffice for a routing on the whole array. -/
theorem cell_prediction : ∃ j : Routing b n, Predicts q j (2*(4342*L) + 6*n) := by
  refine predict_from_hits q pos one f (4342*L) ?_
  have a := hit_average q pos one f L bounds
  have e := hit_errors q pos one f L hn dx bounds
  linarith only [a,e]

/-- Obtain one permutation working for every adaptive set. The constant
is uniform in the symbol width, blocklength and distribution. -/
theorem cell_matching (dy : (n : ℝ)*b - bits (law q Prod.snd) ≤ L) :
    Matched q (139093*L) := by
  obtain ⟨j,h⟩ := cell_prediction q pos one f L hn dx bounds
  obtain ⟨π,ok⟩ := match_prediction h
  refine ⟨π,?_⟩
  intro Ω _ w z pw ow hz S T X Y
  refine (ok Ω w z pw ow hz S).trans ?_
  linarith only [hn,dx,dy]

end Noncomputability.Sampling
end

/- Noncomputability.PointMatching -/
section
/-! # From the observed entropy and pointwise losses to the adaptive matching -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

/-- The two local estimates imply all the bounds needed for the five
partitions. In particular the hit-count estimate is a consequence. -/
theorem likely_cells {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (L : ℝ) (hn : (n : ℝ) ≤ L)
    (dx : (n : ℝ)*b - bits (law q Prod.fst) ≤ L)
    (dy : (n : ℝ)*b - bits (law q Prod.snd) ≤ L)
    (est : LocalEstimates q L) : CellBounds q (likely q) (4*L) := by
  have avg := average_reveal q pos one L hn dx dy est
  have nn := (Nat.cast_nonneg _).trans hn
  refine ⟨split_average q pos one _ (avg (fun x _ => x)).2, ?_⟩
  intro c
  refine ⟨(avg c).1, ?_, ?_⟩
  · refine le_trans (sub_le_sub_left ?_ _) (volume_frame q pos one L dy est c)
    exact mul_le_mul_of_nonneg_left (by linarith only [nn]) (by positivity)
  · refine (sum_le_sum fun t _ => selected_hits q pos one c t).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    refine (add_le_add le_rfl (est c).2).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [nn,hn]) (by positivity)

/-- One permutation for all extensions of the array law, with absolute
constant independent of the symbol width and all three sampling rates. -/
theorem adaptive_of_estimates {K : ℝ} (hK : 1 ≤ K) (h : Estimates K) :
    Adaptive (556372*K) := by
  intro b n q a u p err even ha hu hu1 hp hp1 hn tests
  let L := K*err/(u * min p (1-p))
  have he := (Nat.cast_nonneg _).trans hn
  have sc := sampling_scale a u p err ha hu hu1 hp hp1 he
  have hl : err ≤ L := by
    unfold L
    rw [mul_div_assoc]
    exact sc.trans (le_mul_of_one_le_left (he.trans sc) hK)
  have hl' : err ≤ 4*L := by linarith only [hl,he]
  have localEst := h q a u p err even ha hu hu1 hp hp1 hn tests
  obtain ⟨pos,one,dx,dy,_⟩ := tests
  have cells := likely_cells q pos one L (hn.trans hl) (dx.trans hl) (dy.trans hl)
    localEst
  have result := cell_matching q pos one (likely q) (4*L) (hn.trans hl')
    (dx.trans hl') cells (dy.trans hl')
  convert result using 1
  unfold L
  ring

end Noncomputability.Sampling
end

/- Noncomputability.HashMatching -/
section
/-! # Reduction of adaptive matching to two entropy estimates -/

namespace Noncomputability.Sampling
open Finset
set_option synthInstance.maxSize 8192

theorem local_of_hash {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (L : ℝ) (hn : (n : ℝ) ≤ L)
    (est : HashEstimates q L) : LocalEstimates q (8*L) := by
  intro c
  have nn := (Nat.cast_nonneg _).trans hn
  constructor
  · refine (est c).1.trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only [nn]) (by positivity)
  · refine (sum_le_sum fun t _ => hash_spread q pos one even t.1 (sample c t)).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (est c).2 zero_le_two) le_rfl).trans ?_
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hn]) (by positivity)

/-- The log-loss bound is a consequence of an entropy bound at the
same sampling rates. -/
theorem estimates_of_hash {K : ℝ} (hK : 1 ≤ K) (h : HashBounds K) :
    Estimates (8*K) := by
  intro b n q a u p err even ha hu hu1 hp hp1 hn tests
  have sc := sampling_scale a u p err ha hu hu1 hp hp1 ((Nat.cast_nonneg _).trans hn)
  have hn' := hn.trans sc
  have r := local_of_hash q tests.1 tests.2.1 even _ (hn'.trans
    (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hn') hK))
  rw [← mul_div_assoc] at r
  convert r (h q a u p err even ha hu hu1 hp hp1 hn tests) using 1
  ring

theorem adaptive_of_hash {K : ℝ} (hK : 1 ≤ K) (h : HashBounds K) :
    Adaptive (4450976*K) := by
  rw [show 4450976 * K = 556372 * (8*K) by ring]
  exact adaptive_of_estimates (by linarith only [hK]) (estimates_of_hash hK h)

end Noncomputability.Sampling
end

/- Noncomputability.ArrayMatching -/
section
/-! # A single whole-array estimate suffices for the matching -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

private theorem average_sample {n : ℕ} (c : Pattern) (f : Masks n → Masks n → ℝ)
    (r : Masks n → ℝ) (h : ∀ C, (∑ A, f A C) ≤ Fintype.card (Masks n) * r C) :
    (∑ t : Frame n, f t.1 (sample c t)) ≤ ∑ t : Frame n, r (sample c t) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  change (∑ A, f A (cell c s.1 s.2)) ≤ ∑ _ : Masks n, r (cell c s.1 s.2)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact h _

/-- Both terms are controlled by the same joint entropy. -/
theorem hash_of_array {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (L : ℝ) (nn : 0 ≤ L)
    (dx : (n : ℝ)*b - bits (law q Prod.fst) ≤ L)
    (dy : (n : ℝ)*b - bits (law q Prod.snd) ≤ L)
    (est : ArrayEstimate q L) : HashEstimates q (4*L) := by
  intro c
  have fixed := array_cost q pos one even L dx dy
  constructor
  · refine (average_sample c (fun A C => given q (fun z => retain z.2 C)
      (fun z => retain z.1 A)) (fun C => (C.card : ℝ)*b/2 + arrayCost q C + L/2)
      (fun C => (fixed C).1)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    unfold budget
    linarith only [est c, mul_nonneg (Nat.cast_nonneg (Fintype.card (Frame n))) nn]
  · refine (average_sample c (hashExcess q) (fun C => 2 * arrayCost q C + 2*L)
      (fun C => (excess_average q pos one even C).trans
        (mul_le_mul_of_nonneg_left (fixed C).2 (by positivity)))).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    linarith only [est c]

theorem hash_bounds_of_array {K : ℝ} (hK : 1 ≤ K) (h : ArrayBounds K) :
    HashBounds (4*K) := by
  intro b n q a u p err even ha hu hu1 hp hp1 hn tests
  have sc := sampling_scale a u p err ha hu hu1 hp hp1 ((Nat.cast_nonneg _).trans hn)
  have he := ((Nat.cast_nonneg _).trans hn).trans sc
  have hl := sc.trans (le_mul_of_one_le_left he hK)
  rw [← mul_div_assoc] at hl
  rw [mul_assoc, mul_div_assoc]
  exact hash_of_array q tests.1 tests.2.1 even _ (((Nat.cast_nonneg _).trans hn).trans hl)
    (tests.2.2.1.trans hl) (tests.2.2.2.1.trans hl)
    (h q a u p err even ha hu hu1 hp hp1 hn tests)

theorem adaptive_of_array {K : ℝ} (hK : 1 ≤ K) (h : ArrayBounds K) :
    Adaptive (17803904*K) := by
  rw [show 17803904 * K = 4450976 * (4*K) by ring]
  exact adaptive_of_hash (by linarith only [hK]) (hash_bounds_of_array hK h)

end Noncomputability.Sampling
end

/- Noncomputability.SampleChain -/
section
/-! # Recording a subset by its tuple or by padding with zero -/

namespace Noncomputability.Sampling
open Control Survival Finset
set_option synthInstance.maxSize 8192

/-- The two orders of the chain rule for a joint law. -/
theorem conditioning_swap {Ω I W : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W] (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u)
    (one : ∑ u, w u = 1) (X : Ω → I) (Z : Ω → W) :
    bits (law w Z) + given w X Z = bits (law w X) + given w Z X := by
  rw [given, given, add_sub_cancel, add_sub_cancel]
  apply le_antisymm <;> exact determined_bits w pos one _ _ (fun _ _ e => congrArg Prod.swap e)

/-- For a fixed set, tuple indexing and padding determine one another. -/
theorem tuple_given {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (X : Ω → Rows b n) (Z : Ω → W) (C : Masks n) :
    given w (tuple C ∘ X) Z = given w (fun u => retain (X u) C) Z := by
  apply le_antisymm
  · apply given_le w pos one _ _ _ _ (fun _ _ e => e)
    intro u v _ e
    funext i
    simpa [tuple,retain] using congrFun e (C.equivFin.symm i).val
  · apply given_le w pos one _ _ _ _ (fun _ _ e => e)
    intro u v _ e
    funext i
    by_cases hi : i ∈ C
    · simpa [retain,hi,tuple] using congrFun e (C.equivFin ⟨i,hi⟩)
    · simp [retain,hi]

end Noncomputability.Sampling
end

/- Noncomputability.RetainChord -/
section
/-! # Conditional entropy under sampling with equal inclusion probabilities -/

namespace Noncomputability.Sampling
open Control Survival Finset

variable {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (X : Ω → Rows b n) (Z : Ω → W)
include pos one

/-- Given S, the new information in the union is bounded by the
information in T given the intersection. -/
theorem retain_submodular (S T : Masks n) :
    let f := fun A => given w (fun z => retain (X z) A) Z
    f (S ∩ T) + f (S ∪ T) ≤ f S + f T := by
  intro f
  let Y (A : Masks n) (z : Ω) := retain (X z) A
  have part {A B : Masks n} (sub : A ⊆ B) (u v) (h : Y B u = Y B v) : Y A u = Y A v :=
    retain_subset_eq _ _ _ _ _ sub sub h
  have union := given_factor w pos one (Y (S ∪ T)) (Y S) Z
    (fun u v _ => part subset_union_left u v)
  have inter := given_factor w pos one (Y T) (Y (S ∩ T)) Z
    (fun u v _ => part inter_subset_right u v)
  have cost := given_le w pos one (Y (S ∪ T)) (fun z => (Y S z,Z z))
    (Y T) (fun z => (Y (S ∩ T) z,Z z))
    (fun u v h => Prod.ext (part inter_subset_left u v (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (fun _ _ h e => retain_union_eq _ _ _ _ _ _ (Prod.mk.inj h).1 e)
  change given w (Y (S ∩ T)) Z + given w (Y (S ∪ T)) Z ≤ given w (Y S) Z + given w (Y T) Z
  linarith only [union, inter, cost]

/-- The sampled coordinates retain at least their marginal fraction of
the conditional entropy. The inclusion indicators may be dependent. -/
theorem retain_chord {I : Type} [Fintype I] (r : I → ℝ) (nn : ∀ i, 0 ≤ r i)
    (mass : ∑ i, r i = 1) (A : I → Masks n) (p : ℝ)
    (marg : ∀ i, (∑ j, if i ∈ A j then r j else 0) = p) :
    p * given w X Z ≤ ∑ j, r j * given w (fun z => retain (X z) (A j)) Z := by
  let f := fun A => given w (fun z => retain (X z) A) Z
  have empty : f ∅ = 0 := by
    unfold f given
    apply sub_eq_zero.mpr
    refine le_antisymm (determined_bits w pos one _ _ ?_) (determined_bits w pos one _ _ ?_)
    · intro u v h
      exact Prod.ext h (by funext i; simp [retain])
    · exact fun u v h => (Prod.mk.inj h).1
  have full : f univ = given w X Z := by
    have h : (fun z => retain (X z) univ) = X := by funext z i; simp [retain]
    unfold f
    rw [h]
  have bound := chord f (retain_submodular w pos one X Z) r nn mass A p marg univ
  simpa only [empty, full, univ_inter, mul_zero, zero_add] using bound

end Noncomputability.Sampling
end

/- Noncomputability.ArraySubmodular -/
section
/-! # Submodularity of the cost of a sampled array -/

namespace Noncomputability.Sampling
open Control Switching Finset

/-- For each hash, condition on the hashed array first. The remaining
entropy is submodular in the mask, and the cardinality correction is modular. -/
theorem array_submodular {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (S T : Masks n) :
    arrayCost q (S ∩ T) + arrayCost q (S ∪ T) ≤ arrayCost q S + arrayCost q T := by
  let X (h : Hashes b n) (z : Arrays b n) := hashed h z.1
  let Y (C : Masks n) (z : Arrays b n) := retain z.2 C
  let J (C : Masks n) (h : Hashes b n) := bits (law q (Y C)) + given q (X h) (Y C)
  have each (h : Hashes b n) : J (S ∩ T) h + J (S ∪ T) h ≤ J S h + J T h := by
    unfold J
    simp only [conditioning_swap q pos one (X h)]
    rw [add_add_add_comm, add_add_add_comm _ (given q (Y S) (X h))]
    exact add_le_add le_rfl (retain_submodular q pos one Prod.snd (X h) S T)
  haveI := hash_nonempty b
  let N := (Fintype.card (Hashes b n) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have avg (C) : (∑ h, J C h) / N =
      bits (law q (Y C)) + arrayMean q Prod.fst (Y C) := by
    unfold J
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn.ne']
    rfl
  have joint := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun h _ => each h) hn.le
  simp only [sum_add_distrib, add_div, avg] at joint
  simp only [arrayCost]
  rw [sub_add_sub_comm, sub_add_sub_comm _ _ (bits (law q (Y T)) + arrayMean q Prod.fst (Y T))]
  refine sub_le_sub joint (le_of_eq ?_)
  have card : ((S ∩ T).card : ℝ) + (S ∪ T).card = (S.card : ℝ) + T.card := by
    exact_mod_cast card_inter_add_card_union S T
  linear_combination -(b : ℝ) / 2 * card

end Noncomputability.Sampling
end

/- Noncomputability.RateTransfer -/
section
/-! # Transferring a Bernoulli entropy estimate to a union of cells

The mask selected by a pattern has independent coordinates. Intersecting
it with an independent mask thins it to any smaller inclusion probability.
For larger probabilities the same argument applies to complements.
-/

noncomputable section
namespace Noncomputability.Sampling
open Finset

variable {n : ℕ}

private abbrev LocalFrame := Bool × Bool × Bool

private def keep (c : Pattern) (x : LocalFrame) : Bool := c x.2.1 x.2.2

private def rate (c : Pattern) : ℝ :=
  (∑ x : LocalFrame, bit (keep c x)) / (Fintype.card LocalFrame : ℝ)

private theorem rate_le_one (c : Pattern) : rate c ≤ 1 := by
  rw [rate, div_le_iff₀ (by positivity), one_mul]
  have h (x : LocalFrame) (_ : x ∈ univ) : bit (keep c x) ≤ 1 := by
    unfold bit
    split <;> simp
  simpa using sum_le_sum h

private theorem rate_compl (c : Pattern) : rate (fun x y => !c x y) = 1 - rate c := by
  have h (x : LocalFrame) : bit (keep (fun i j => !c i j) x) = 1 - bit (keep c x) := by
    change bit (!(keep c x)) = _
    cases keep c x <;> simp [bit]
  simp only [rate, h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    sub_div, div_self (by positivity : (Fintype.card LocalFrame : ℝ) ≠ 0)]

private def indicators (n : ℕ) : Masks n ≃ (Fin n → Bool) where
  toFun S i := decide (i ∈ S)
  invFun x := univ.filter fun i => x i
  left_inv S := by ext i; simp
  right_inv x := by funext i; simp

private def zip {A B X Y : Type} (e : A ≃ (Fin n → X)) (f : B ≃ (Fin n → Y)) :
    A × B ≃ (Fin n → X × Y) :=
  (e.prodCongr f).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm

private def frameBits (n : ℕ) : Frame n ≃ (Fin n → LocalFrame) :=
  zip (indicators n) (zip (indicators n) (indicators n))

private def term (c : Pattern) (r : ℝ) (a : Bool) (z : LocalFrame × Bool) : ℝ :=
  if (keep c z.1 && z.2) = a then (if z.2 then r else 1-r) else 0

private theorem single_rate (c : Pattern) (r : ℝ) (a : Bool) :
    (∑ z, term c r a z) = (Fintype.card LocalFrame : ℝ) *
      (if a then rate c * r else 1 - rate c * r) := by
  have single (x : LocalFrame) : (∑ j : Bool, term c r a (x,j)) =
      if a then bit (keep c x) * r else 1 - bit (keep c x) * r := by
    cases a <;> cases h : keep c x <;> simp [term, h, bit]
  rw [Fintype.sum_prod_type]
  simp_rw [single]
  have nz : (Fintype.card LocalFrame : ℝ) ≠ 0 := by positivity
  cases a <;> simp only [Bool.false_eq_true, if_false, if_true, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_mul, rate] <;>
    field_simp

private theorem mask_term (c : Pattern) (r : ℝ) (U : Masks n) (t : Frame n) (S : Masks n) :
    (∏ i, term c r (decide (i ∈ U)) (zip (frameBits n) (indicators n) (t,S) i)) =
      if sample c t ∩ S = U then maskMass r S else 0 := by
  let z := zip (frameBits n) (indicators n) (t,S)
  have local_eq (i) : term c r (decide (i ∈ U)) (z i) =
      if (i ∈ sample c t ∩ S ↔ i ∈ U) then (if i ∈ S then r else 1-r) else 0 := by
    change (if (c (decide (i ∈ t.2.1)) (decide (i ∈ t.2.2)) && decide (i ∈ S)) =
        decide (i ∈ U) then (if decide (i ∈ S) then r else 1-r) else 0) = _
    by_cases hu : i ∈ U <;> by_cases hs : i ∈ S <;> simp [hu, hs, sample, cell]
  by_cases eq : sample c t ∩ S = U
  · rw [if_pos eq]
    refine prod_congr rfl fun i _ => ?_
    rw [local_eq, if_pos (by rw [eq])]
  · rw [if_neg eq]
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => eq (Finset.ext h))
    exact prod_eq_zero (mem_univ i) ((local_eq i).trans (if_neg hi))

private theorem thin_law (c : Pattern) (r : ℝ) (U : Masks n) :
    (∑ t : Frame n, ∑ S, if sample c t ∩ S = U then maskMass r S else 0) =
      (Fintype.card (Frame n) : ℝ) * maskMass (rate c * r) U := by
  let F (i : Fin n) := term c r (decide (i ∈ U))
  have count : Fintype.card (Frame n) = Fintype.card LocalFrame ^ n := by
    rw [Fintype.card_congr (frameBits n), Fintype.card_fun, Fintype.card_fin]
  calc
    _ = ∏ i, ∑ z, F i z := by
      conv_rhs => rw [Fintype.prod_sum F, ← (zip (frameBits n) (indicators n)).sum_comp,
        Fintype.sum_prod_type]
      exact sum_congr rfl fun t _ => sum_congr rfl fun S _ => (mask_term c r U t S).symm
    _ = _ := by
      simp only [F, single_rate, decide_eq_true_eq, prod_mul_distrib, prod_const, card_univ,
        Fintype.card_fin, count, Nat.cast_pow, maskMass]

private theorem thin_mean (c : Pattern) (r : ℝ) (f : Masks n → ℝ) :
    (∑ t : Frame n, ∑ S, maskMass r S * f (sample c t ∩ S)) =
      (Fintype.card (Frame n) : ℝ) * ∑ U, maskMass (rate c * r) U * f U := by
  rw [mul_sum]
  simp only [← mul_assoc, ← thin_law, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun S _ => by simp

private theorem thin_bound (f : Masks n → ℝ) (nn : ∀ S, 0 ≤ f S)
    (sub : ∀ S T, f (S ∩ T) + f (S ∪ T) ≤ f S + f T)
    (p : ℝ) (hp : 0 < p) (c : Pattern) (small : p ≤ rate c) :
    p * (∑ t : Frame n, f (sample c t)) ≤
      Fintype.card (Frame n) * ∑ S, maskMass p S * f S := by
  let r := p / rate c
  have hc := hp.trans_le small
  have hr : 0 ≤ r := (div_pos hp hc).le
  have hr1 : r ≤ 1 := (div_le_one hc).mpr small
  have pr : rate c * r = p := mul_div_cancel₀ p hc.ne'
  have lower : p ≤ r := by
    exact pr.ge.trans (mul_le_of_le_one_left hr (rate_le_one c))
  obtain ⟨pos,one,marg⟩ := mask_law n r hr hr1
  have step (U : Masks n) : p * f U ≤ ∑ S, maskMass r S * f (U ∩ S) := by
    refine le_trans ?_ (chord f sub (maskMass r) pos one id r marg U)
    exact (mul_le_mul_of_nonneg_right lower (nn U)).trans
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hr1) (nn _)))
  have total := sum_le_sum (s := univ) fun t : Frame n => fun _ => step (sample c t)
  rw [← mul_sum, thin_mean, pr] at total
  exact total

/-- A nonnegative submodular cost need not be monotone. Thinning the
pattern or its complement gives a bound uniform in its inclusion rate. -/
theorem rate_transfer (f : Masks n → ℝ) (nn : ∀ S, 0 ≤ f S)
    (sub : ∀ S T, f (S ∩ T) + f (S ∪ T) ≤ f S + f T)
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (c : Pattern) :
    min p (1-p) * (∑ t : Frame n, f (sample c t)) ≤
      Fintype.card (Frame n) * ∑ S, maskMass p S * f S := by
  have pos : 0 ≤ ∑ t : Frame n, f (sample c t) := sum_nonneg fun _ _ => nn _
  rcases le_total p (rate c) with small | large
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) pos).trans
      (thin_bound f nn sub p hp c small)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) pos).trans ?_
  have dual (S T : Masks n) :
      f (S ∩ T)ᶜ + f (S ∪ T)ᶜ ≤ f Sᶜ + f Tᶜ := by
    rw [compl_inter, compl_union, add_comm]
    exact sub _ _
  have event (t : Frame n) : (sample (fun x y => !c x y) t)ᶜ = sample c t := by
    ext i
    simp [sample, cell]
  have comp : (∑ S : Masks n, maskMass (1-p) S * f Sᶜ) =
      ∑ S, maskMass p S * f S := by
    let e : Equiv.Perm (Masks n) := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
    refine sum_equiv e (by simp) fun S _ => ?_
    refine congrArg (· * f Sᶜ) ?_
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ S <;> simp [e,h]
  have inv := thin_bound (fun S => f Sᶜ) (fun S => nn Sᶜ) dual (1-p)
    (sub_pos.mpr hp1) (fun x y => !c x y) (by rw [rate_compl]; exact sub_le_sub_left large _)
  simp only [event, comp] at inv
  exact inv

end Noncomputability.Sampling
end
end

/- Noncomputability.ModeLaw -/
section
/-! # Marginals of the independent observation modes -/

namespace Noncomputability.Sampling
open Finset

/-- An event on one coordinate under a product law has its original probability. -/
theorem coordinate_event {X : Type} [Fintype X] {n : ℕ} (p : X → ℝ) (one : ∑ x, p x = 1)
    (i : Fin n) (P : X → Prop) [DecidablePred P] :
    (∑ k : Fin n → X, if P (k i) then ∏ j, p (k j) else 0) =
      ∑ x, if P x then p x else 0 := by
  let q (j : Fin n) (x : X) := if j = i then (if P x then p x else 0) else p x
  have term (k : Fin n → X) :
      (if P (k i) then ∏ j, p (k j) else 0) = ∏ j, q j (k j) := by
    by_cases hi : P (k i)
    · rw [if_pos hi]
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst j; simp [q, hi]
      · simp [q, hj]
    · rw [if_neg hi]
      exact (prod_eq_zero (mem_univ i) (by simp [q, hi])).symm
  have row (j : Fin n) : ∑ x, q j x = if j = i then ∑ x, if P x then p x else 0 else 1 := by
    by_cases h : j = i <;> simp [q, h, one]
  simp_rw [term, ← Fintype.prod_sum q, row]
  simp

theorem mode_law (n : ℕ) (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (h : a+u ≤ 1) :
    (∀ k : Fin n → Option Bool, 0 ≤ modeLaw a u k) ∧
    (∑ k : Fin n → Option Bool, modeLaw a u k) = 1 ∧
    (∀ i : Fin n, (∑ k : Fin n → Option Bool, if i ∈ activeMask k then modeLaw a u k else 0) = a+u) ∧
    (∀ i : Fin n, (∑ k : Fin n → Option Bool, if i ∈ rawMask k then modeLaw a u k else 0) = a) := by
  have one : ∑ v, modeMass a u v = 1 := by
    simp only [Fintype.sum_option, Fintype.sum_bool, modeMass]
    ring
  have nn (v) : 0 ≤ modeMass a u v := by
    rcases v with _ | ⟨_|_⟩
    · change 0 ≤ 1-a-u
      linarith only [h]
    · exact hu
    · exact ha
  refine ⟨fun k => prod_nonneg fun j _ => nn (k j), ?_, ?_, ?_⟩
  · simpa [modeLaw, one] using (Fintype.prod_sum (fun _ : Fin n => modeMass a u)).symm
  · intro i
    simpa [activeMask, modeLaw, Fintype.sum_option, Fintype.sum_bool, modeMass] using
      coordinate_event (modeMass a u) one i (fun v => v.isSome = true)
  · intro i
    simpa [rawMask, modeLaw, Fintype.sum_option, Fintype.sum_bool, modeMass] using
      coordinate_event (modeMass a u) one i (fun v => v = some true)

end Noncomputability.Sampling
end

/- Noncomputability.DrawEntropy -/
section
/-! # Entropy of sampled messages with public hashes -/

namespace Noncomputability.Sampling
open Control Switching Survival Finset

variable {b n : ℕ}

private theorem draw_weight (a u : ℝ) (k : Fin n → Option Bool) (h : Hashes b n) :
    drawLaw a u (withHash k h) = modeLaw a u k / (Fintype.card (Hashes b n) : ℝ) := by
  change (∏ i, modeMass a u (k i) / (Fintype.card (Hash b) : ℝ)) = _
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  simp only [modeLaw, Hashes, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- A draw is an independent mode vector and a uniform tuple of hashes,
including a hash for each raw or omitted coordinate. -/
theorem draw_decompose (a u : ℝ) (f : (Fin n → Draw b) → ℝ) :
    (∑ d, drawLaw a u d * f d) =
      (∑ h : Hashes b n, ∑ k : Fin n → Option Bool, modeLaw a u k * f (withHash k h)) /
        (Fintype.card (Hashes b n) : ℝ) := by
  let e : Hashes b n × (Fin n → Option Bool) ≃ (Fin n → Draw b) :=
    ⟨fun p => withHash p.2 p.1, fun d => (fun i => (d i).2, fun i => (d i).1),
     fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  change drawLaw a u (withHash k h) * f (withHash k h) = _
  rw [draw_weight, div_mul_eq_mul_div]

theorem draw_law (b n : ℕ) (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (h : a+u ≤ 1) :
    (∀ d : Fin n → Draw b, 0 ≤ drawLaw a u d) ∧ (∑ d : Fin n → Draw b, drawLaw a u d) = 1 := by
  obtain ⟨pos, one, -⟩ := mode_law n a u ha hu h
  haveI := hash_nonempty b
  constructor
  · intro d
    change 0 ≤ drawLaw a u (withHash (fun i => (d i).1) (fun i => (d i).2))
    rw [draw_weight]
    exact div_nonneg (pos _) (by positivity)
  · have eq := draw_decompose a u (fun _ : Fin n → Draw b => 1)
    simpa only [mul_one, one, sum_const, card_univ, nsmul_eq_mul, div_self
      (show (Fintype.card (Hashes b n) : ℝ) ≠ 0 by positivity)] using eq

private theorem message_width (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (k : Fin n → Option Bool) (h : Hashes b n) :
    bits (law q (fun z => message (withHash k h) z.1)) ≤
      ((activeMask k).card + ((rawMask k).card : ℝ)) * (b : ℝ) / 2 := by
  have sub : rawMask k ⊆ activeMask k := by
    intro i hi
    simp [activeMask, (mem_filter.mp hi).2]
  let A := activeMask k \ rawMask k
  have mem (i) : i ∈ A ↔ k i = some false := by
    rcases eq : k i with _ | ⟨_|_⟩ <;> simp [A, activeMask, rawMask, eq]
  let X (z : Arrays b n) := retain z.1 (rawMask k)
  let Y (z : Arrays b n) := retain (hashed h z.1) A
  have recover := determined_bits q pos one (fun z => message (withHash k h) z.1)
    (fun z => (X z,Y z)) (by
      intro z v hv
      funext i
      refine Prod.ext ?_ ?_
      · simpa [message, withHash, X, retain, rawMask] using! congrFun (Prod.mk.inj hv).1 i
      · simpa only [message, withHash, Y, retain, hashed, mem] using! congrFun (Prod.mk.inj hv).2 i)
  refine (recover.trans (observed_pair q pos one X Y)).trans
    ((add_le_add (fixed_bits q pos one Prod.fst (rawMask k))
      (fixed_bits q pos one (fun z => hashed h z.1) A)).trans_eq ?_)
  have width : ((b / 2 : ℕ) : ℝ) * 2 = b := by
    exact_mod_cast Nat.div_mul_cancel even
  unfold A
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
  linear_combination ((activeMask k).card - ((rawMask k).card : ℝ)) / 2 * width

private theorem mean_size {T : Type} [Fintype T] (p : T → ℝ) (A : T → Masks n) (r : ℝ)
    (marg : ∀ i, (∑ t, if i ∈ A t then p t else 0) = r) :
    (∑ t, p t * (A t).card) = n * r := by
  have each (t) : p t * (A t).card = ∑ i, if i ∈ A t then p t else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [each]
  rw [sum_comm]
  simp only [marg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Raw coordinates cost at most b bits and hashed coordinates at most b/2
bits, even if the input rows are arbitrarily dependent. -/
theorem draw_entropy (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (even : 2 ∣ b) (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (h : a+u ≤ 1) :
    (∑ d : Fin n → Draw b, drawLaw a u d * bits (law q (fun z => message d z.1))) ≤
      (a+u/2)*n*b := by
  haveI := hash_nonempty b
  obtain ⟨nn, -, active, raw⟩ := mode_law n a u ha hu h
  rw [draw_decompose, div_le_iff₀ (by positivity), mul_comm _ (Fintype.card (Hashes b n) : ℝ)]
  refine (sum_le_card_nsmul _ _ ((a+u/2)*n*b) ?_).trans_eq ?_
  · intro g _
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (message_width q pos one even k g) (nn k)).trans_eq ?_
    simp only [← mul_div_assoc, ← mul_assoc, mul_add, ← sum_div, ← sum_mul, sum_add_distrib,
      mean_size _ _ _ active, mean_size _ _ _ raw]
    ring
  · rw [card_univ, nsmul_eq_mul]

end Noncomputability.Sampling
end

/- Noncomputability.DrawLower -/
section
/-! # Lower bound on the information in a sampled message -/

namespace Noncomputability.Sampling
open Survival Switching Finset

variable {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}

/-- At a raw position the hash can be evaluated from the reported word.
At every other active position the hash is itself the reported value. -/
private theorem decode (k : Fin n → Option Bool) (h : Hashes b n) (x y : Rows b n)
    (e : message (withHash k h) x = message (withHash k h) y) :
    (retain (hashed h x) (activeMask k), retain x (rawMask k)) =
      (retain (hashed h y) (activeMask k), retain y (rawMask k)) := by
  apply Prod.ext
  · funext i
    have eq := congrFun e i
    rcases hi : k i with _ | ⟨_|_⟩
    · simp [retain, activeMask, hi]
    · simpa [message, withHash, hi, retain, activeMask, hashed] using eq
    · have same : x i = y i := by simpa [message, withHash, hi] using eq
      simp [retain, activeMask, hi, hashed, same]
  · funext i
    simpa [retain, rawMask, message, withHash] using! congrArg Prod.fst (congrFun e i)

variable (w : Ω → ℝ) (pos : ∀ z, 0 ≤ w z) (one : ∑ z, w z = 1)

include pos one

private theorem fixed_message (X : Ω → Rows b n) (Z : Ω → W)
    (h : Hashes b n) (k : Fin n → Option Bool) :
    let U := fun z => hashed h (X z)
    given w (fun z => retain (U z) (activeMask k)) Z +
      given w (fun z => retain (X z) (rawMask k)) (fun z => (U z,Z z)) ≤
      given w (fun z => message (withHash k h) (X z)) Z := by
  intro U
  let A := fun z => retain (U z) (activeMask k)
  let B := fun z => retain (X z) (rawMask k)
  have extra := given_le w pos one B (fun z => (U z,Z z)) B (fun z => (A z,Z z))
    (fun _ _ e => Prod.ext (congrArg (fun x => retain x (activeMask k)) (Prod.mk.inj e).1)
      (Prod.mk.inj e).2) (fun _ _ _ e => e)
  have both := given_le w pos one (fun z => (A z,B z)) Z
    (fun z => message (withHash k h) (X z)) Z (fun _ _ e => e)
    (fun x y _ => decode k h (X x) (X y))
  rw [given_chain w pos one A B Z] at both
  exact (add_le_add le_rfl extra).trans both

variable (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (h : a+u ≤ 1)
    (X : Ω → Rows b n) (Z : Ω → W)

include ha hu h

/-- The active and raw masks can be dependent. Each application of the
chord inequality uses only the inclusion probability of its own mask. -/
private theorem fixed_hash (H : Hashes b n) :
    a * given w X Z + u * given w (fun z => hashed H (X z)) Z ≤
      ∑ k, modeLaw a u k * given w (fun z => message (withHash k H) (X z)) Z := by
  let U := fun z => hashed H (X z)
  obtain ⟨nn,mass,active,raw⟩ := mode_law n a u ha hu h
  have first := retain_chord w pos one U Z (modeLaw a u) nn mass activeMask (a+u) active
  have second := retain_chord w pos one X (fun z => (U z,Z z)) (modeLaw a u) nn mass rawMask a raw
  have factor := given_factor w pos one X U Z (fun _ _ _ e => congrArg (hashed H) e)
  refine le_trans ?_ ((add_le_add first second).trans ?_)
  · rw [factor]
    exact le_of_eq (by unfold U; ring)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (fixed_message w pos one X Z H k) (nn k)

/-- The mean message entropy contains both the full-array contribution
from raw words and the mean hashed-array contribution from hashed words. -/
theorem draw_lower :
    a * given w X Z + u * arrayMean w X Z ≤
      ∑ d : Fin n → Draw b, drawLaw a u d * given w (fun z => message d (X z)) Z := by
  letI := hash_nonempty b
  have nz : 0 < (Fintype.card (Hashes b n) : ℝ) := by positivity
  have total := sum_le_sum (s := univ) fun H _ => fixed_hash w pos one a u ha hu h X Z H
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at total
  rw [draw_decompose a u (fun d => given w (fun z => message d (X z)) Z), le_div_iff₀ nz,
    arrayMean, add_mul, mul_assoc u, div_mul_cancel₀ _ nz.ne', mul_comm (a * _)]
  exact total

end Noncomputability.Sampling
end

/- Noncomputability.DrawScore -/
section
/-! # The information score as an entropy difference -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

/-- At fixed second sample C, the conditional entropy of each public
message can be computed in either order. The alphabet bound applies to
the unconditional entropy, even for inputs correlated across positions. -/
theorem draw_score {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (a u : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (h : a+u ≤ 1) (C : Masks n) :
    let Z := fun z : Arrays b n => retain z.2 C
    let M := fun d (z : Arrays b n) => message d z.1
    bits (law q Z) + (∑ d, drawLaw a u d * given q (M d) Z) +
      (∑ d, drawLaw a u d * ((b : ℝ)*C.card - given q (tuple C ∘ Prod.snd) (M d))) ≤
      (a+u/2)*n*b + (b : ℝ)*C.card := by
  intro Z M
  have mass := (draw_law b n a u ha hu h).2
  have step (d : Fin n → Draw b) :
      bits (law q Z) + given q (M d) Z +
        ((b : ℝ)*C.card - given q (tuple C ∘ Prod.snd) (M d)) =
      bits (law q (M d)) + (b : ℝ)*C.card := by
    rw [tuple_given q pos one Prod.snd (M d) C, conditioning_swap q pos one (M d) Z]
    unfold Z
    ring
  have avg := sum_congr (s₁ := univ) rfl (fun d _ => congrArg (drawLaw a u d * ·) (step d))
  simp only [mul_add, sum_add_distrib] at avg
  rw [← sum_mul,mass,one_mul,← sum_mul,mass,one_mul] at avg
  rw [avg]
  exact add_le_add (draw_entropy q pos one even a u ha hu h) le_rfl

end Noncomputability.Sampling
end


