-- Prove2me | solution 1 for OnlineListLabeling.fixedAmbientLevelSum
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T02:37:24.55848+00:00
-- url     : https://prove2.me/submissions/b81d41d8-7d09-4629-95a1-8615f4d3311a

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding
import Definitions.hex_ad.hex_0d.Def_OnlineListLabeling_Layouts
import Definitions.hex_f7.hex_96.Def_OnlineListLabeling_FixedOccupancyZeno

/- Counterexamples/FiniteHistory.lean -/
open scoped BigOperators

namespace OnlineListLabeling
namespace Counterexample

theorem mean_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem mean_affine {α : Type} [Fintype α] [Nonempty α] (a b : ℝ) (f : α → ℝ) :
    mean (fun x => a * f x - b) = a * mean f - b := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  unfold mean
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sub_div, mul_div_assoc, mul_comm (↑(Fintype.card α) : ℝ),
    mul_div_cancel_right₀ _ hc]

theorem mean_mul_left {α : Type} [Fintype α] (a : ℝ) (f : α → ℝ) :
    mean (fun x => a * f x) = a * mean f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem mean_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    mean f = mean (fun a => f (e a)) := by
  unfold mean
  rw [Fintype.card_congr e]
  congr 1
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

theorem mean_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    mean f = mean (fun a : α => mean (fun b : β => f (a, b))) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm (↑(Fintype.card β) : ℝ)]

/-- A uniform finite history can be sampled by appending one independent uniform symbol. -/
theorem mean_snoc {α : Type} [Fintype α] (i : ℕ) (f : (Fin (i + 1) → α) → ℝ) :
    mean f = mean (fun p : Fin i → α => mean (fun a : α => f (Fin.snoc p a))) := by
  let e : ((Fin i → α) × α) ≃ (Fin (i + 1) → α) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => α))
  rw [mean_equiv e f, mean_prod]
  rfl

theorem mean_prefix {α : Type} [Fintype α] [Nonempty α] {k n : ℕ} (hkn : k ≤ n)
    (f : (Fin k → α) → ℝ) :
    mean (fun p : Fin n → α => f (fun j : Fin k => p (j.castLE hkn))) = mean f := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkn
  change mean (fun p : Fin (k + s) → α => f (fun j : Fin k => p (j.castAdd s))) = mean f
  rw [mean_equiv (Fin.appendEquiv k s), mean_prod]
  change mean (fun a : Fin k → α =>
    mean (fun b : Fin s → α => f (fun j => Fin.append a b (j.castAdd s)))) = mean f
  simp only [Fin.append_left]
  congr 1
  funext a
  simp [mean]

theorem mean_zipped {α β : Type} [Fintype α] [Fintype β] (i : ℕ)
    (f : (Fin i → α × β) → ℝ) :
    mean f = mean (fun a : Fin i → α => mean (fun b : Fin i → β => f (fun j => (a j, b j)))) := by
  rw [mean_equiv (Equiv.arrowProdEquivProdArrow (Fin i) (fun _ => α) (fun _ => β)).symm f, mean_prod]
  rfl

/--
Iterating a lower bound given each history allows a varying multiplicative factor and
additive loss. The sum of the losses bounds their total effect when the factors are at most one.
-/
theorem finiteHistoryLowerBound {α : Type} [Fintype α] [Nonempty α]
    (f : (i : ℕ) → (Fin i → α) → ℝ) (factor loss : ℕ → ℝ)
    (hfactor : ∀ i, 0 ≤ factor i ∧ factor i ≤ 1) (hloss : ∀ i, 0 ≤ loss i)
    (hstep : ∀ i (p : Fin i → α),
      factor i * f i p - loss i ≤ mean (fun a : α => f (i + 1) (Fin.snoc p a))) :
    ∀ t, (∏ i ∈ Finset.range t, factor i) * mean (f 0) -
      (∑ i ∈ Finset.range t, loss i) ≤ mean (f t) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      have hsum : 0 ≤ ∑ i ∈ Finset.range t, loss i :=
        Finset.sum_nonneg fun i _ => hloss i
      have hcase := mul_le_mul_of_nonneg_left ih (hfactor t).1
      have hdiscount := mul_le_mul_of_nonneg_right (hfactor t).2 hsum
      rw [mean_snoc]
      refine le_trans ?_ (mean_mono (hstep t))
      rw [mean_affine, Finset.prod_range_succ, Finset.sum_range_succ]
      nlinarith only [hcase, hdiscount]

/-- Successful length-t binary paths count toward cost if they charge distinct moved ranks. -/
theorem pathCharges_bound {α : Type} [Fintype α] {n t : ℕ} (r : Fin (n + 1))
    (pair : α → LayoutPair n) (good : α → (Fin t → Bool) → Prop)
    [∀ a p, Decidable (good a p)]
    (charge : (a : α) → {p : Fin t → Bool // good a p} → Fin n)
    (hcharge : ∀ a, Function.Injective (charge a))
    (hmoved : ∀ a p, (pair a).1 (charge a p) ≠ (pair a).2 (r.succAbove (charge a p))) :
    (2 : ℝ) ^ t * mean (fun a : α => mean (fun p : Fin t → Bool => if good a p then 1 else 0)) ≤
      mean (fun a : α => (editCost r (pair a).1 (pair a).2 : ℝ)) := by
  classical
  have hcard : (Fintype.card (Fin t → Bool) : ℝ) = 2 ^ t := by
    simp
  have hpos : (0 : ℝ) < 2 ^ t := by positivity
  have hpoint (a : α) : (2 : ℝ) ^ t * mean (fun p : Fin t → Bool => if good a p then 1 else 0) ≤
      (editCost r (pair a).1 (pair a).2 : ℝ) := by
    let T := Finset.univ.filter fun i : Fin n => (pair a).1 i ≠ (pair a).2 (r.succAbove i)
    have hinj : Function.Injective
        (fun p : {p : Fin t → Bool // good a p} => (⟨charge a p, by simp [T, hmoved a p]⟩ : T)) :=
      fun _ _ h => hcharge a (congrArg Subtype.val h)
    have hc : (Finset.univ.filter (good a)).card ≤ T.card := by
      have h := Fintype.card_le_of_injective _ hinj
      simpa [Fintype.card_subtype, T] using h
    unfold mean
    rw [hcard, ← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne', ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold editCost
    exact_mod_cast hc.trans (Nat.le_add_left _ _)
  have h := mean_mono hpoint
  unfold mean at h ⊢
  simpa only [← Finset.mul_sum, mul_div_assoc] using h

end Counterexample
end OnlineListLabeling

/- Counterexamples/UniformPivot.lean -/
open scoped BigOperators

namespace OnlineListLabeling
namespace Counterexample

variable {α : Type} [LinearOrder α]

/-- The rank in a nonempty window with minimum permuted priority. -/
noncomputable def pivot (s : Finset α) (hs : s.Nonempty) (π : Equiv.Perm α) : α :=
  π.symm ((s.image π).min' (hs.image π))

theorem pivot_mem (s : Finset α) (hs : s.Nonempty) (π : Equiv.Perm α) : pivot s hs π ∈ s := by
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image π) (hs.image π))
  simpa only [pivot, ← he, Equiv.symm_apply_apply] using hx

theorem pivot_le (s : Finset α) (hs : s.Nonempty) (π : Equiv.Perm α) {x : α} (hx : x ∈ s) :
    π (pivot s hs π) ≤ π x := by
  rw [pivot, Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)

theorem pivot_eq_iff (s : Finset α) (hs : s.Nonempty) (π : Equiv.Perm α) (x : α) :
    pivot s hs π = x ↔ x ∈ s ∧ ∀ y ∈ s, π x ≤ π y := by
  constructor
  · rintro rfl
    exact ⟨pivot_mem s hs π, fun _ => pivot_le s hs π⟩
  · rintro ⟨hx, hmin⟩
    exact π.injective (le_antisymm (pivot_le s hs π hx) (hmin _ (pivot_mem s hs π)))

theorem pivot_eq_of_subset {s t : Finset α} (hs : s.Nonempty) (ht : t.Nonempty)
    (hsub : s ⊆ t) (π : Equiv.Perm α) (hmem : pivot t ht π ∈ s) :
    pivot s hs π = pivot t ht π :=
  (pivot_eq_iff _ _ _ _).2 ⟨hmem, fun _ hy => pivot_le t ht π (hsub hy)⟩

private def swapInputs (x y : α) : Equiv.Perm α ≃ Equiv.Perm α where
  toFun π := (Equiv.swap x y).trans π
  invFun π := (Equiv.swap x y).trans π
  left_inv π := by
    change (Equiv.swap x y).trans ((Equiv.swap x y).trans π) = π
    rw [← Equiv.trans_assoc, Equiv.swap_swap, Equiv.refl_trans]
  right_inv π := by
    change (Equiv.swap x y).trans ((Equiv.swap x y).trans π) = π
    rw [← Equiv.trans_assoc, Equiv.swap_swap, Equiv.refl_trans]

private theorem pivotSwapIff (s : Finset α) (hs : s.Nonempty) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (π : Equiv.Perm α) :
    pivot s hs π = x ↔ pivot s hs (swapInputs x y π) = y := by
  rw [pivot_eq_iff, pivot_eq_iff]
  simp only [hx, hy, true_and]
  have hswap (a) (ha : a ∈ s) : Equiv.swap x y a ∈ s := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  change (∀ a ∈ s, π x ≤ π a) ↔
    ∀ a ∈ s, π (Equiv.swap x y y) ≤ π (Equiv.swap x y a)
  rw [Equiv.swap_apply_right]
  constructor
  · intro h a ha
    exact h _ (hswap a ha)
  · intro h a ha
    simpa only [← Equiv.trans_apply, Equiv.swap_swap, Equiv.refl_apply] using
      h (Equiv.swap x y a) (hswap a ha)

variable [Fintype α]

private theorem meanPivotAtomEq (s : Finset α) (hs : s.Nonempty) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) :
    mean (fun π : Equiv.Perm α => if pivot s hs π = x then (1 : ℝ) else 0) =
      mean (fun π : Equiv.Perm α => if pivot s hs π = y then (1 : ℝ) else 0) := by
  unfold mean
  congr 1
  apply Fintype.sum_equiv (swapInputs x y)
  intro π
  by_cases hw : pivot s hs π = x
  · simp only [if_pos hw, if_pos ((pivotSwapIff s hs hx hy π).1 hw)]
  · simp only [if_neg hw, if_neg (fun hy' => hw ((pivotSwapIff s hs hx hy π).2 hy'))]

private theorem meanPivotMemSum (s : Finset α) (hs : s.Nonempty) (t : Finset α) :
    mean (fun π : Equiv.Perm α => if pivot s hs π ∈ t then (1 : ℝ) else 0) =
      ∑ y ∈ t, mean (fun π : Equiv.Perm α => if pivot s hs π = y then (1 : ℝ) else 0) := by
  unfold mean
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  simp [Finset.sum_ite_eq]

/-- The uniform-permutation minimum falls in a subwindow with probability its relative size. -/
theorem meanPivotMem (s : Finset α) (hs : s.Nonempty) (t : Finset α) (ht : t ⊆ s) :
    mean (fun π : Equiv.Perm α => if pivot s hs π ∈ t then (1 : ℝ) else 0) =
      (t.card : ℝ) / s.card := by
  have he : ∃ x, x ∈ s := hs
  let x := he.choose
  have hx : x ∈ s := he.choose_spec
  let atom := mean (fun π : Equiv.Perm α => if pivot s hs π = x then (1 : ℝ) else 0)
  have hon (y : α) (hy : y ∈ s) :
      mean (fun π : Equiv.Perm α => if pivot s hs π = y then (1 : ℝ) else 0) = atom :=
    meanPivotAtomEq s hs hy hx
  have hs0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hs
  have hperm : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by positivity
  have hmass : (s.card : ℝ) * atom = 1 := by
    calc
      _ = ∑ y ∈ s, mean (fun π : Equiv.Perm α => if pivot s hs π = y then (1 : ℝ) else 0) := by
        rw [Finset.sum_congr rfl hon, Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by rw [← meanPivotMemSum s hs s]; simp [pivot_mem, mean, hperm]
  have hatom : atom = 1 / (s.card : ℝ) :=
    (eq_div_iff hs0).2 (by simpa only [mul_comm] using hmass)
  rw [meanPivotMemSum s hs t, Finset.sum_congr rfl (fun y hy => hon y (ht hy)), Finset.sum_const,
    nsmul_eq_mul, hatom, mul_one_div]

/-- Agreement holds whenever the minimum of the combined window lies in the common part. -/
theorem meanPivotDisagreement_le (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty) :
    mean (fun π : Equiv.Perm α => if pivot s hs π ≠ pivot t ht π then (1 : ℝ) else 0) ≤
      ((s ∪ t) \ (s ∩ t)).card / ((s ∪ t).card : ℝ) := by
  have hu : (s ∪ t).Nonempty := hs.mono Finset.subset_union_left
  rw [← meanPivotMem (s ∪ t) hu ((s ∪ t) \ (s ∩ t)) Finset.sdiff_subset]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro π _
  by_cases h : pivot s hs π ≠ pivot t ht π
  · have hn : pivot (s ∪ t) hu π ∉ s ∩ t := by
      intro hm
      obtain ⟨hms, hmt⟩ := Finset.mem_inter.mp hm
      exact h ((pivot_eq_of_subset hs hu Finset.subset_union_left π hms).trans
        (pivot_eq_of_subset ht hu Finset.subset_union_right π hmt).symm)
    simp only [if_pos h, if_pos (Finset.mem_sdiff.mpr ⟨pivot_mem _ _ _, hn⟩), le_refl]
  · simp only [if_neg h]
    split <;> norm_num

private theorem card_intervalWidth (s : Finset ℕ) (lo hi : ℝ) (width : ℕ)
    (h : ∀ j ∈ s, lo ≤ (j : ℝ) ∧ (j : ℝ) ≤ hi) (hwidth : hi - lo ≤ width) :
    s.card ≤ width + 1 := by
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha : a ∈ s := Finset.min'_mem _ _
    have hsub : s ⊆ Finset.Icc a (a + width) := by
      intro j hj
      have hja : (j : ℝ) ≤ (a : ℝ) + width := by linarith [(h a ha).1, (h j hj).2]
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le s j hj, by exact_mod_cast hja⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Endpoint movements of size at most one and a rank shift of size at most one
affect only two strips of width four, plus any exceptional rank. -/
theorem windowDisagreement_card (base s t exceptions : Finset ℕ) (rank : ℕ → ℝ)
    (l u l' u' : ℝ) (he : exceptions.card ≤ 1)
    (hl : |l - l'| ≤ 1) (hu : |u - u'| ≤ 1)
    (hs : ∀ j, j ∈ s ↔ j ∈ base ∧ l ≤ (j : ℝ) ∧ (j : ℝ) ≤ u)
    (ht : t ⊆ base)
    (ht' : ∀ j ∈ base, j ∉ exceptions → (j ∈ t ↔ l' ≤ rank j ∧ rank j ≤ u'))
    (hshift : ∀ j ∈ base, j ∉ exceptions → |rank j - (j : ℝ)| ≤ 1) :
    ((s ∪ t) \ (s ∩ t)).card ≤ 11 := by
  let lower := base.filter fun j : ℕ => l - 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ l + 2
  let upper := base.filter fun j : ℕ => u - 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ u + 2
  have hsub : (s ∪ t) \ (s ∩ t) ⊆ lower ∪ upper ∪ exceptions := by
    intro j hj
    by_cases hej : j ∈ exceptions
    · exact Finset.mem_union_right _ hej
    apply Finset.mem_union_left
    obtain ⟨hunion, hnot⟩ := Finset.mem_sdiff.mp hj
    have hbase : j ∈ base := (Finset.mem_union.mp hunion).elim
      (fun h => ((hs j).1 h).1) (fun h => ht h)
    have hδ := abs_le.mp (hshift j hbase hej)
    have hδl := abs_le.mp hl
    have hδu := abs_le.mp hu
    have hlo (hmin : l - 2 ≤ (j : ℝ)) (hmax : (j : ℝ) ≤ l + 2) : j ∈ lower ∪ upper :=
      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbase, hmin, hmax⟩)
    have hhi (hmin : u - 2 ≤ (j : ℝ)) (hmax : (j : ℝ) ≤ u + 2) : j ∈ lower ∪ upper :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbase, hmin, hmax⟩)
    by_cases hsj : j ∈ s
    · have ⟨_, hjl, hju⟩ := (hs j).1 hsj
      have hnt : ¬ (l' ≤ rank j ∧ rank j ≤ u') := fun hb =>
        hnot (Finset.mem_inter.mpr ⟨hsj, (ht' j hbase hej).2 hb⟩)
      by_cases hlow : l' ≤ rank j
      · have hhigh : u' < rank j := lt_of_not_ge (fun hh => hnt ⟨hlow, hh⟩)
        exact hhi (by linarith [hδ.2, hδu.2]) (by linarith)
      · exact hlo (by linarith) (by linarith [lt_of_not_ge hlow, hδ.1, hδl.1])
    · have htj := (Finset.mem_union.mp hunion).resolve_left hsj
      obtain ⟨hjl, hju⟩ := (ht' j hbase hej).1 htj
      by_cases hlow : l ≤ (j : ℝ)
      · have hhigh : u < (j : ℝ) := lt_of_not_ge (fun hh => hsj ((hs j).2 ⟨hbase, hlow, hh⟩))
        exact hhi (by linarith) (by linarith [hδu.1, hδ.1])
      · exact hlo (by linarith [hδl.2, hδ.2]) (by linarith [lt_of_not_ge hlow])
  have hlower : lower.card ≤ 5 := card_intervalWidth lower (l - 2) (l + 2) 4
    (fun j hj => (Finset.mem_filter.mp hj).2) (by norm_num)
  have hupper : upper.card ≤ 5 := card_intervalWidth upper (u - 2) (u + 2) 4
    (fun j hj => (Finset.mem_filter.mp hj).2) (by norm_num)
  have hcard := Finset.card_le_card hsub
  have h₁ := Finset.card_union_le lower upper
  have h₂ := Finset.card_union_le (lower ∪ upper) exceptions
  omega

end Counterexample
end OnlineListLabeling

/- Counterexamples/Theorem14.lean -/
open OnlineListLabeling

/-!
# A candidate-window threshold in the canonical Zeno law

The argument below gives an asymptotic counterexample to the published Lean statements of
Lemma 11 and Theorem 14. The complete mathematical proof for Theorem 14 is in `Theorem14.md`.
The Lean lemmas check the integer candidate switch and several estimates in the probability
argument. `ThresholdCharges.lean` reduces the exact negation of Theorem 14 to the remaining
success-probability bound for a fixed shift.

## Parameters

Take an integer h tending to infinity and let N = 2^h. Choose a power of two D with
16√h ≤ D < 32√h, set i = log₂(N/D), and use ambient slack parameter θ = 4√h/D.
Thus 1/8 < θ ≤ 1/4. It suffices to take h = 4^b as b grows, with D = 2^(b+4).
On this subsequence θ = 1/4 and the shifted parameter ε = 2/3 are fixed. Compare
the canonical layouts of N and N−1 items with the same
priorities for surviving identities, in an ambient array of 3N/2 slots. This is a legal
capacity for the larger occupancy and θ. The initial recursion fuel is h+1, so fuel does
not stop any split at or before depth i+1. A level-a node in the large tree has nominal
count U = N/2^a. For actual count b, write x = (b/U − 1)/θ. Its candidate window, in one-based
local ranks, is centered at b/2 and has radius

    R = U θ (1/2 − |x|) / √h.

For a node with |x| ≤ 1/8 and a ≤ i, this gives (3/2)2^(i−a) ≤ R ≤ 2·2^(i−a).
All windows used below lie strictly inside the local rank range once h is large. The
occupancy and candidate counts are then comparable to U and U/√h, respectively.

## Paths on which the two trees agree

Fix the deleted large rank j ≤ N/16. Also sample an independent uniformly random geometric
left/right path of length i. Prescribe its first five directions to select the sixth of the
32 depth-five intervals from the left. For large h this interval consists entirely of original
ranks between N/8 and N/4. Indeed each of the first five splits differs from a rank bisection
by O(N/√h), so both endpoints differ from 5N/32 and 6N/32 by O(N/√h).

Consider nodes reached through common ancestor pivots, labeling both candidate sets by
original item identity. The two node sets differ at most by the deleted item, so the local
center differs by at most 1/2 and a surviving item's local rank differs by at most one.
The two nominal counts differ by 2^(−a), and the reciprocal logarithmic square roots differ
by O(1/(Nh^(3/2))), by the mean value theorem. The radius formula

    (U θ/2 − |b − U|) / √h

therefore changes by O(1/√h). The two candidate sets differ in at most an absolute constant
number of item identities. At a central node (|x| ≤ 1/8) with R large, both trees split.
Their pivots are equal if the lowest-priority item in the union lies in the intersection.
Conditional on the earlier levels, the priority permutation at this level is fresh and
uniform. Hence the conditional probability of disagreement is O(1/R), uniformly in j.
After the prescribed five directions, the node contains no deleted item. On common-pivot
paths below this node the two local item sets, counts, centers, and slot intervals coincide.

Fix J = 8 and L = ⌈√h⌉ + J + 1. There is an absolute positive lower bound, for all sufficiently
large h, on the probability of reaching depth i−L through common pivots with |x| ≤ 1/8
throughout, including the probability of the prescribed five directions. To see this,
consider first just the large tree on these geometric paths. Each increment in x is bounded
by 1/√h. It is symmetric conditional on the chosen pivot when the direction is fair. At
depth five we have |x| ≤ 5/√h. At each subsequent step kill the path if it leaves the
central band and use the potential f(x) = cos(4πx) inside the band, with zero potential on
killed paths. From inside the band, the next value lies in [−1/4,1/4] for large h, so
assigning zero outside the band only increases the potential relative to the cosine.
For a step of magnitude u, the two cosines average to f(x) cos(4πu). This is at least
(1 − 8π²/h) f(x). Iterating at most h times gives a positive absolute lower bound on
the probability of central survival, since f is at most one and its initial value is
at least 1/2. Until depth i−L the central radii are Ω(2^(i−a)). The sum of conditional
disagreement probabilities along central paths before depth i−L is O(2^(−L)), by the
geometric series. The first five steps obey the same estimate since their x values are
at most 5/√h. Removing paths with a disagreement leaves a positive absolute probability.

## Hitting the threshold

For each of the next ⌈√h⌉ steps (ending at depth i−J−1), select the direction that moves x
toward zero and require the common pivot to lie between offsets R/2 and 3R/4 above the
center. This strip is inside both candidate windows and contains Ω(R) choices, since
a ≤ i−J−2, R is large, and the radius difference is O(1/√h). The conditional probability
of this joint pivot and direction event is bounded below by a positive constant. The
step magnitude in x is between 3/(8√h) and 3/(4√h). The magnitude |x| stays inside the
central band and after these steps is at most 3/(4√h): above that threshold each step
reduces it by at least 3/(8√h), and once below it the next magnitude remains below it.

At depth i−J−1, require the common pivot to give left count exactly U/2 and take the left
branch. The required offset from the center is |b−U|/2 ≤ 3Uθ/(8√h), so this pivot is in
both windows for large h. Its selection has probability bounded below by a positive
constant, since here U/D = 2^(J+1) is fixed. From the next node to depth i, require exact
median pivots at each remaining split. The counts are nominal, their radii before the
final depth are at least four in the large tree and within o(1) in the small tree, and
these finitely many pivot selections have probability bounded below by a positive
constant independent of h. Thus a proportion at least exp(−O(√h)) of the length-i paths
in expectation reach a common depth-i subproblem of count exactly D in the prescribed
depth-five interval.

At this subproblem the large radius is exactly two, so the large candidate count is five.
Writing L' = log₂(N−1), the smaller radius is

    ((1 − 1/N) D θ/2 − D/N) / √L' < 2.

Here √L' ≥ (1−1/N)√h for large N, since h−L' ≤ 3/N and
h[1−(1−1/N)^2] ≥ 3/N. Thus the small node has at most three candidates and is a leaf.
The common slot interval has width 3D/2. With probability 1/5 the large pivot gives
left count D/2+2. Its left child has width 3D/4 and is a leaf because its radius is at
most one. The third item in this common node occupies relative slot 3 in the small
endpoint and relative slot ⌊3D/(D+4)⌋ = 2 in the large endpoint for D ≥ 8. The item survives.

## Consequences for the two statements

Different successful length-i paths reach disjoint common subproblems, so their charged
items are distinct. Conditional on any j ≤ N/16, the expected canonical deletion cost
is at least

    2^i exp(−O(√h)) = (N/D) exp(−O(√h)).

There is constant probability of such a j under a uniform deletion rank. The lower
bound grows faster than any power of h, whereas Lemma 11 would give O(h^(3/2)) because
θ is bounded away from zero.

For the shifted law let the real capacity be m = 3N/4 and the larger real occupancy
be n+1 = N/4. Choose ε = 2θ/(1−θ), so 2/7 < ε ≤ 2/3 and ε/(2+ε) = θ. The edit is legal
since (1+ε)(n+1) ≤ m, and the ambient larger occupancy is m+n+1 = N. Fix real edit
rank zero. A constant fraction of shift offsets satisfy q ≤ N/16, so the ambient
deleted rank j = q meets the condition above. The crop keeps every original item in
the prescribed interval between N/8 and N/4. Subtracting q preserves the inequality
between the two slots of each charged survivor, since both slots are at least q
by the ordered-layout rank bound used in Lemma 13. The same asymptotic lower bound
therefore applies to the expected raw edit cost of the shifted law. Any policy with
the required realization has that insertion cost, and its deletion cost is equal
by symmetry. This contradicts the cost bound in Theorem 14 for this family.
-/

namespace OnlineListLabeling

private theorem candidatesNodup (s : Subproblem) (N : ℕ) (θ : ℝ) :
    (s.candidates N θ).Nodup := by
  unfold Subproblem.candidates
  exact List.nodup_range.filter _

private theorem windowMembership (s : Subproblem) (N : ℕ) (θ : ℝ) (a : ℕ)
    (hs : s.count = 2 * a) (j : ℕ) :
    j ∈ s.candidates N θ ↔
      j < s.count ∧ |(j : ℝ) + 1 - a| ≤
        ((N : ℝ) / 2 ^ s.level) * s.slack N θ / Real.sqrt (logCost N) := by
  unfold Subproblem.candidates
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hs, Nat.cast_mul, Nat.cast_ofNat]
  rw [abs_le]
  constructor
  · rintro ⟨h, hl, hr⟩
    exact ⟨h, by linarith, by linarith⟩
  · rintro ⟨h, hl, hr⟩
    exact ⟨h, by linarith, by linarith⟩

theorem centeredWindowAtTwo (s : Subproblem) (N a : ℕ) (θ : ℝ)
    (ha : 3 ≤ a) (hs : s.count = 2 * a)
    (hR : ((N : ℝ) / 2 ^ s.level) * s.slack N θ / Real.sqrt (logCost N) = 2) :
    (s.candidates N θ).length = 5 := by
  have hset : (s.candidates N θ).toFinset = Finset.Icc (a - 3) (a + 1) := by
    ext j
    rw [List.mem_toFinset, windowMembership s N θ a hs j, hR, abs_le, Finset.mem_Icc, hs]
    constructor
    · rintro ⟨_, hl, hr⟩
      have hl' : (a : ℝ) ≤ (j : ℝ) + 3 := by linarith
      have hr' : (j : ℝ) ≤ (a : ℝ) + 1 := by linarith
      have h₁ : a ≤ j + 3 := by exact_mod_cast hl'
      have h₂ : j ≤ a + 1 := by exact_mod_cast hr'
      omega
    · rintro ⟨hl, hr⟩
      have h₁ : a ≤ j + 3 := by omega
      have hl' : (a : ℝ) ≤ (j : ℝ) + 3 := by exact_mod_cast h₁
      have hr' : (j : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast hr
      exact ⟨by omega, by linarith, by linarith⟩
  rw [← List.toFinset_card_of_nodup (candidatesNodup s N θ), hset, Nat.card_Icc]
  omega

theorem centeredWindowBelowTwo (s : Subproblem) (N a : ℕ) (θ : ℝ)
    (ha : 2 ≤ a) (hs : s.count = 2 * a)
    (hR : ((N : ℝ) / 2 ^ s.level) * s.slack N θ / Real.sqrt (logCost N) < 2) :
    (s.candidates N θ).length ≤ 3 := by
  have hset : (s.candidates N θ).toFinset ⊆ Finset.Icc (a - 2) a := by
    intro j hj
    rw [List.mem_toFinset, windowMembership s N θ a hs j] at hj
    rw [Finset.mem_Icc]
    have h := abs_lt.mp (hj.2.trans_lt hR)
    have hl : (a : ℝ) < (j : ℝ) + 3 := by linarith [h.1]
    have hr : (j : ℝ) < (a : ℝ) + 1 := by linarith [h.2]
    have hl' : a < j + 3 := by exact_mod_cast hl
    have hr' : j < a + 1 := by exact_mod_cast hr
    omega
  rw [← List.toFinset_card_of_nodup (candidatesNodup s N θ)]
  have h := Finset.card_le_card hset
  rw [Nat.card_Icc] at h
  omega

private theorem logStepBound (N : ℕ) (hN : 8 ≤ N) :
    logCost N - logCost (N - 1) ≤ 3 / (N : ℝ) := by
  have hreal : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := by linarith
  have hsmall : 0 < (N : ℝ) - 1 := by linarith
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogpos : 0 < Real.log 2 := by linarith
  have hquot : Real.log ((N : ℝ) / (N - 1)) ≤ 1 / ((N : ℝ) - 1) := by
    calc
      _ ≤ (N : ℝ) / (N - 1) - 1 := Real.log_le_sub_one_of_pos (div_pos hpos hsmall)
      _ = _ := by field_simp; ring
  have hbound : 1 / ((N : ℝ) - 1) ≤ (3 / (N : ℝ)) * Real.log 2 := by
    calc
      _ ≤ (3 / (N : ℝ)) * (1 / 2) := by
        rw [← mul_div_right_comm]
        exact (div_le_div_iff₀ hsmall hpos).2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  unfold logCost Real.logb
  rw [hcast, ← sub_div, ← Real.log_div hpos.ne' hsmall.ne']
  exact (div_le_iff₀ hlogpos).2 (hquot.trans hbound)

private theorem sqrtLogStep (N : ℕ) (hN : 8 ≤ N) :
    (((N : ℝ) - 1) / N) * Real.sqrt (logCost N) ≤ Real.sqrt (logCost (N - 1)) := by
  have hreal : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := by linarith
  have hlog : 3 ≤ logCost N := by
    have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ N := by
      calc
        (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
        _ ≤ _ := hreal
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2 ^ (3 : ℕ)) hpow
    simpa [logCost, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hlogpos : 0 ≤ logCost N := by linarith
  let t : ℝ := ((N : ℝ) - 1) / N
  have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have ht₁ : t ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  have hgap : 1 / (N : ℝ) ≤ 1 - t ^ 2 := by
    have he : 1 - t = 1 / (N : ℝ) := by
      dsimp only [t]
      field_simp
      ring
    rw [← he]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have hstep := logStepBound N hN
  have hg := mul_le_mul hgap hlog (by norm_num : (0 : ℝ) ≤ 3)
    ((by positivity : 0 ≤ 1 / (N : ℝ)).trans hgap)
  change t * Real.sqrt (logCost N) ≤ _
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hlogpos]
  have hbudget : 3 / (N : ℝ) ≤ (1 - t ^ 2) * logCost N := by
    simpa only [div_mul_eq_mul_div, one_mul, mul_comm] using hg
  nlinarith only [hstep, hbudget]

private theorem centeredDeletionRadii (s : Subproblem) (N : ℕ) (hN : 8 ≤ N)
    (hCount : 0 < s.count)
    (hNominal : (N : ℝ) / 2 ^ s.level = (s.count : ℝ)) :
    let θ := 4 * Real.sqrt (logCost N) / (s.count : ℝ)
    ((N : ℝ) / 2 ^ s.level) * s.slack N θ / Real.sqrt (logCost N) = 2 ∧
    (((N - 1 : ℕ) : ℝ) / 2 ^ s.level) * s.slack (N - 1) θ / Real.sqrt (logCost (N - 1)) < 2 := by
  let D : ℝ := s.count
  let θ := 4 * Real.sqrt (logCost N) / D
  let t : ℝ := ((N : ℝ) - 1) / N
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsmall : 0 < (N : ℝ) - 1 := by
    have : (8 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hD : 0 < D := by
    change 0 < (s.count : ℝ)
    exact_mod_cast hCount
  have ht : 0 < t := div_pos hsmall hNpos
  have ht₁ : t < 1 := (div_lt_iff₀ hNpos).2 (by linarith)
  have hroot : 0 < Real.sqrt (logCost N) := by
    apply Real.sqrt_pos.2
    exact Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
  have hroot' : 0 < Real.sqrt (logCost (N - 1)) :=
    (mul_pos ht hroot).trans_le (sqrtLogStep N hN)
  have hθ : D * (θ / 2) = 2 * Real.sqrt (logCost N) := by
    dsimp only [θ]
    field_simp
    ring
  have hlarge : ((N : ℝ) / 2 ^ s.level) * s.slack N θ / Real.sqrt (logCost N) = 2 := by
    unfold Subproblem.slack margin Subproblem.density
    rw [hNominal]
    change D * (θ / 2 - |D / D - 1|) / Real.sqrt (logCost N) = 2
    rw [div_self hD.ne', sub_self, abs_zero, sub_zero, hθ]
    field_simp
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  have hnominalSmall : ((N - 1 : ℕ) : ℝ) / 2 ^ s.level = t * D := by
    rw [hcast]
    change (↑N - 1) / 2 ^ s.level = t * (s.count : ℝ)
    rw [← hNominal]
    dsimp only [t]
    field_simp
  have hsmallDensity : 0 ≤ s.density (N - 1) - 1 := by
    rw [Subproblem.density, hnominalSmall, sub_nonneg, le_div_iff₀ (mul_pos ht hD)]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right ht₁.le hD.le)
  have hsmallRadius :
      ((N - 1 : ℕ) : ℝ) / 2 ^ s.level * s.slack (N - 1) θ /
        Real.sqrt (logCost (N - 1)) < 2 := by
    rw [hnominalSmall, Subproblem.slack, margin, abs_of_nonneg hsmallDensity, Subproblem.density,
      hnominalSmall]
    apply (div_lt_iff₀ hroot').2
    change t * D * (θ / 2 - (D / (t * D) - 1)) < _
    have hmul : t * D * (D / (t * D)) = D := by field_simp
    have heq : t * D * (θ / 2 - (D / (t * D) - 1)) = t * (D * (θ / 2)) + (t * D - D) := by
      rw [mul_sub, mul_sub, hmul, mul_one, mul_assoc]
      ring
    rw [heq, hθ]
    have hlt : t * D < D := by simpa only [one_mul] using mul_lt_mul_of_pos_right ht₁ hD
    have hs : t * Real.sqrt (logCost N) ≤ Real.sqrt (logCost (N - 1)) := sqrtLogStep N hN
    linarith only [hlt, hs]
  exact ⟨hlarge, hsmallRadius⟩

theorem centeredDeletionSwitch (s : Subproblem) (N a : ℕ) (hN : 8 ≤ N) (ha : 3 ≤ a)
    (hCount : s.count = 2 * a)
    (hNominal : (N : ℝ) / 2 ^ s.level = (s.count : ℝ)) :
    let θ := 4 * Real.sqrt (logCost N) / (s.count : ℝ)
    (s.candidates N θ).length = 5 ∧ (s.candidates (N - 1) θ).length ≤ 3 := by
  let θ := 4 * Real.sqrt (logCost N) / (s.count : ℝ)
  obtain ⟨hlarge, hsmallRadius⟩ := centeredDeletionRadii s N hN (by omega) hNominal
  exact ⟨centeredWindowAtTwo s N a θ ha hCount hlarge,
    centeredWindowBelowTwo s (N - 1) a θ (by omega) hCount hsmallRadius⟩

theorem thresholdLeafSlotChange (a : ℕ) (ha : 2 ≤ a) :
    2 * (6 * a) / (4 * a) = 3 ∧ 2 * (3 * a) / (2 * a + 2) = 2 := by
  constructor
  · apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
    · exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  · apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
    · exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)

private theorem windowGap (s : Subproblem) (N : ℕ) (θ : ℝ) {j k : ℕ}
    (hj : j ∈ s.candidates N θ) (hk : k ∈ s.candidates N θ)
    (hR : ((N : ℝ) / 2 ^ s.level) * s.slack N θ / Real.sqrt (logCost N) ≤ 1) :
    k ≤ j + 2 := by
  unfold Subproblem.candidates at hj hk
  obtain ⟨_, hj⟩ := List.mem_filter.mp hj
  obtain ⟨_, hk⟩ := List.mem_filter.mp hk
  have hl := (of_decide_eq_true hj).1
  have hu := (of_decide_eq_true hk).2
  have h : (k : ℝ) ≤ (j : ℝ) + 2 := by linarith only [hl, hu, hR]
  exact_mod_cast h

private theorem windowAtMostThree (s : Subproblem) (N : ℕ) (θ : ℝ)
    (hR : ((N : ℝ) / 2 ^ s.level) * s.slack N θ / Real.sqrt (logCost N) ≤ 1) :
    (s.candidates N θ).length ≤ 3 := by
  let t := (s.candidates N θ).toFinset
  by_cases hne : t.Nonempty
  · let j := t.min' hne
    have hj : j ∈ t := Finset.min'_mem _ _
    have hsub : t ⊆ Finset.Icc j (j + 2) := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le t k hk,
        windowGap s N θ (List.mem_toFinset.mp hj) (List.mem_toFinset.mp hk) hR⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hcard : t.card ≤ 3 := by omega
    simpa only [t, List.toFinset_card_of_nodup (candidatesNodup s N θ)] using hcard
  · have ht : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [← List.toFinset_card_of_nodup (candidatesNodup s N θ)]
    change t.card ≤ 3
    simp [ht]

private theorem terminal_of_candidates (N : ℕ) (θ : ℝ) (p : Priority) (fuel : ℕ)
    (s : Subproblem) (hle : (s.candidates N θ).length ≤ 4) :
    buildZenoTree N θ p fuel s = .leaf s := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [buildZenoTree, if_pos hle]

private theorem pivotFoldFacts (score : ℕ → ℕ) (xs : List ℕ) (start : ℕ) :
    let result := xs.foldl (fun a b => if score b < score a then b else a) start
    result ∈ start :: xs ∧ ∀ j ∈ start :: xs, score result ≤ score j := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    let next := if score x < score start then x else start
    have hchoice : next = x ∨ next = start := by
      dsimp [next]
      split <;> simp
    have hscore : score next ≤ score start ∧ score next ≤ score x := by
      dsimp [next]
      split <;> omega
    obtain ⟨hmem, hmin⟩ := ih next
    change (xs.foldl _ next ∈ start :: x :: xs) ∧ _
    have hincl : ∀ j ∈ next :: xs, j ∈ start :: x :: xs := by
      intro j hj
      rcases List.mem_cons.mp hj with hj | hj
      · rcases hchoice with he | he <;> simp [hj, he]
      · simp [hj]
    refine ⟨hincl _ hmem, ?_⟩
    intro j hj
    change score (xs.foldl _ next) ≤ score j
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (hmin next (by simp)).trans hscore.1
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (hmin next (by simp)).trans hscore.2
    · exact hmin _ (by simp [hj])

theorem pivotFoldOfUniqueMinimum (score : ℕ → ℕ) (xs : List ℕ) (x : ℕ)
    (hx : x ∈ xs) (hmin : ∀ j ∈ xs, j ≠ x → score x < score j) :
    xs.foldl (fun a b => if score b < score a then b else a) (xs.headD 0) = x := by
  have hhead : xs.headD 0 ∈ xs := by cases xs <;> simp_all
  obtain ⟨hm, hscore⟩ := pivotFoldFacts score xs (xs.headD 0)
  apply by_contradiction
  intro hne
  have hfoldmem : xs.foldl (fun a b => if score b < score a then b else a) (xs.headD 0) ∈ xs := by
    rcases List.mem_cons.mp hm with h | h
    · rwa [h]
    · exact h
  exact (not_lt_of_ge (hscore x (by simp [hx]))) (hmin _ hfoldmem hne)

/-- A common subproblem at the threshold charges its third item on the stated pivot event. -/
theorem centeredSubproblemMovesThird (s : Subproblem) (N a fuel smallFuel smallStart : ℕ)
    (largePriority smallPriority : Priority) (hN : 8 ≤ N) (ha : 2 ≤ a)
    (hc : s.count = 4 * a) (hw : s.width = 6 * a)
    (hnominal : (N : ℝ) / 2 ^ s.level = (s.count : ℝ))
    (hmin : let θ := 4 * Real.sqrt (logCost N) / (s.count : ℝ)
      ∀ j ∈ s.candidates N θ, j ≠ 2 * a + 1 →
        largePriority s.level (s.firstRank + (2 * a + 1)) <
          largePriority s.level (s.firstRank + j)) :
    let θ := 4 * Real.sqrt (logCost N) / (s.count : ℝ)
    (buildZenoTree (N - 1) θ smallPriority smallFuel {s with firstRank := smallStart}).slot 2 =
      s.firstSlot + 3 ∧
    (buildZenoTree N θ largePriority (fuel + 1) s).slot 2 = s.firstSlot + 2 := by
  let L := Real.sqrt (logCost N)
  let θ := 4 * L / (s.count : ℝ)
  have hL : 0 < L := Real.sqrt_pos.2
    (Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega)))
  obtain ⟨hr, -⟩ := centeredDeletionRadii s N hN (by omega) hnominal
  have hcount : s.count = 2 * (2 * a) := by omega
  obtain ⟨hfive, hsmall⟩ := centeredDeletionSwitch s N (2 * a) hN (by omega) hcount hnominal
  have hpivot : 2 * a + 1 ∈ s.candidates N θ := by
    rw [windowMembership s N θ (2 * a) hcount]
    refine ⟨by omega, ?_⟩
    rw [show ((N : ℝ) / 2 ^ s.level) * s.slack N θ / L = 2 from hr]
    push_cast
    rw [show 2 * (a : ℝ) + 1 + 1 - 2 * (a : ℝ) = 2 by ring]
    norm_num
  have hp := pivotFoldOfUniqueMinimum (fun j => largePriority s.level (s.firstRank + j))
    (s.candidates N θ) (2 * a + 1) hpivot hmin
  let left : Subproblem :=
    ⟨s.level + 1, s.firstRank, 2 * a + 2, s.firstSlot, s.width / 2⟩
  have hwidth : s.width / 2 = 3 * a := by omega
  have hnominalLeft : (N : ℝ) / 2 ^ left.level = (s.count : ℝ) / 2 := by
    change (N : ℝ) / 2 ^ (s.level + 1) = _
    rw [pow_succ, ← div_div, hnominal]
  have hleftR : ((N : ℝ) / 2 ^ left.level) * left.slack N θ / L ≤ 1 := by
    have hslack : left.slack N θ ≤ θ / 2 := by
      unfold Subproblem.slack margin
      exact sub_le_self _ (abs_nonneg _)
    apply (div_le_iff₀ hL).2
    rw [one_mul, hnominalLeft]
    calc
      (s.count : ℝ) / 2 * left.slack N θ ≤ (s.count : ℝ) / 2 * (θ / 2) :=
        mul_le_mul_of_nonneg_left hslack (by positivity)
      _ = L := by
        have hc0 : (s.count : ℝ) ≠ 0 := by exact_mod_cast (show s.count ≠ 0 by omega)
        dsimp [θ]
        field_simp
        ring
  have hleft := terminal_of_candidates N θ largePriority fuel left
    ((windowAtMostThree left N θ hleftR).trans (by decide))
  have hsmall' := terminal_of_candidates (N - 1) θ smallPriority smallFuel
    {s with firstRank := smallStart} (hsmall.trans (by decide))
  obtain ⟨hslotSmall, hslotLarge⟩ := thresholdLeafSlotChange a ha
  change (buildZenoTree (N - 1) θ smallPriority smallFuel {s with firstRank := smallStart}).slot 2 =
    s.firstSlot + 3 ∧ (buildZenoTree N θ largePriority (fuel + 1) s).slot 2 = s.firstSlot + 2
  constructor
  · rw [hsmall']
    simp only [ZenoTree.slot, hc, hw, hslotSmall]
  · have hbranch : ¬ (s.candidates N θ).length ≤ 4 := by
      change (s.candidates N (4 * L / (s.count : ℝ))).length = 5 at hfive
      rw [hfive]
      decide
    simp only [buildZenoTree, if_neg hbranch, hp, ZenoTree.slot]
    rw [if_pos (show 2 < 2 * a + 1 + 1 by omega)]
    change (buildZenoTree N θ largePriority fuel left).slot 2 = _
    rw [hleft]
    change s.firstSlot + 2 * (s.width / 2) / (2 * a + 2) = _
    rw [hwidth, hslotLarge]

namespace Counterexample

/-- Geometric directions, with the offset measured in ranks of the starting tree. -/
def geometricSubtree (t : ZenoTree) : (i : ℕ) → (Fin i → Bool) → Option (ℕ × ZenoTree)
  | 0, _ => some (0, t)
  | i + 1, p =>
    match t with
    | .leaf _ => none
    | .branch _ k l r =>
      if p 0 then
        (geometricSubtree r i (fun j => p j.succ)).map (fun (j, u) => (k + j, u))
      else
        geometricSubtree l i (fun j => p j.succ)

/-- Branch counts agree with the rank intervals used by slot lookup. -/
def HasRankIntervals : ZenoTree → Prop
  | .leaf _ => True
  | .branch s k l r =>
    k = l.root.count ∧ s.count = k + r.root.count ∧ HasRankIntervals l ∧ HasRankIntervals r

private theorem root_buildZenoTree (N : ℕ) (θ : ℝ) (p : Priority) (fuel : ℕ) (s : Subproblem) :
    (buildZenoTree N θ p fuel s).root = s := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    by_cases hstop : (s.candidates N θ).length ≤ 4
    · simp [buildZenoTree, hstop, ZenoTree.root]
    · simp [buildZenoTree, hstop, ZenoTree.root]

theorem build_hasRankIntervals (N : ℕ) (θ : ℝ) (p : Priority) (fuel : ℕ) (s : Subproblem) :
    HasRankIntervals (buildZenoTree N θ p fuel s) := by
  induction fuel generalizing s with
  | zero => trivial
  | succ fuel ih =>
    by_cases hstop : (s.candidates N θ).length ≤ 4
    · rw [terminal_of_candidates N θ p (fuel + 1) s hstop]
      trivial
    · let xs := s.candidates N θ
      let score : ℕ → ℕ := fun j => p s.level (s.firstRank + j)
      let x := xs.foldl (fun a b => if score b < score a then b else a) (xs.headD 0)
      have hhead : xs.headD 0 ∈ xs := by
        have hnonempty : xs ≠ [] := by
          intro he
          exact hstop (by change xs.length ≤ 4; simp [he])
        cases he : xs with
        | nil => exact (hnonempty he).elim
        | cons j js => simp
      have hx : x ∈ xs := by
        rcases List.mem_cons.mp (pivotFoldFacts score xs (xs.headD 0)).1 with he | he
        · change x = xs.headD 0 at he
          rw [he]
          exact hhead
        · exact he
      have hxs : x < s.count := by
        change x ∈ s.candidates N θ at hx
        unfold Subproblem.candidates at hx
        exact List.mem_range.mp (List.mem_filter.mp hx).1
      simp only [buildZenoTree, if_neg hstop, HasRankIntervals, root_buildZenoTree]
      refine ⟨True.intro, ?_, ih _, ih _⟩
      change s.count = x + 1 + (s.count - (x + 1))
      omega

private theorem geometricSubtree_left {s : Subproblem} {k i offset : ℕ} {l r u : ZenoTree}
    {p : Fin (i + 1) → Bool} (hp : p 0 = false)
    (h : geometricSubtree (.branch s k l r) (i + 1) p = some (offset, u)) :
    geometricSubtree l i (fun j => p j.succ) = some (offset, u) := by
  simpa only [geometricSubtree, hp, Bool.false_eq_true, if_false] using h

private theorem geometricSubtree_right {s : Subproblem} {k i offset : ℕ} {l r u : ZenoTree}
    {p : Fin (i + 1) → Bool} (hp : p 0 = true)
    (h : geometricSubtree (.branch s k l r) (i + 1) p = some (offset, u)) :
    ∃ d, geometricSubtree r i (fun j => p j.succ) = some (d, u) ∧ offset = k + d := by
  simp only [geometricSubtree, hp, if_true] at h
  cases he : geometricSubtree r i (fun j => p j.succ) with
  | none => simp [he] at h
  | some data =>
    obtain ⟨d, v⟩ := data
    simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hoff, rfl⟩ := h
    exact ⟨d, rfl, hoff.symm⟩

theorem geometricSubtree_bound_slot (t : ZenoTree) (ht : HasRankIntervals t) (i : ℕ)
    (p : Fin i → Bool) {offset : ℕ} {u : ZenoTree}
    (h : geometricSubtree t i p = some (offset, u)) :
    offset + u.root.count ≤ t.root.count ∧ ∀ j < u.root.count, t.slot (offset + j) = u.slot j := by
  induction i generalizing t offset u with
  | zero =>
    simp only [geometricSubtree, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ i ih =>
    cases t with
    | leaf s => simp [geometricSubtree] at h
    | branch s k l r =>
      obtain ⟨hleft, hsum, hl, hr⟩ := ht
      cases hp : p 0 with
      | false =>
        have ⟨hcount, hslot⟩ := ih l hl (fun j => p j.succ) (geometricSubtree_left hp h)
        refine ⟨by change offset + u.root.count ≤ s.count; omega, ?_⟩
        intro j hj
        rw [ZenoTree.slot, if_pos (by omega)]
        exact hslot _ hj
      | true =>
        obtain ⟨d, hd, rfl⟩ := geometricSubtree_right hp h
        have ⟨hcount, hslot⟩ := ih r hr (fun j => p j.succ) hd
        refine ⟨by change k + d + u.root.count ≤ s.count; omega, ?_⟩
        intro j hj
        rw [ZenoTree.slot, if_neg (by omega), show k + d + j - k = d + j by omega]
        exact hslot _ hj

/-- Two geometric paths of the same length that contain the same root rank are equal. -/
theorem geometricPaths_eq_of_commonRank (t : ZenoTree) (ht : HasRankIntervals t)
    (i : ℕ) (p q : Fin i → Bool) {po qo j j' : ℕ} {u v : ZenoTree}
    (hp : geometricSubtree t i p = some (po, u)) (hq : geometricSubtree t i q = some (qo, v))
    (hj : j < u.root.count) (hj' : j' < v.root.count) (he : po + j = qo + j') : p = q := by
  induction i generalizing t po qo u v with
  | zero => funext x; exact Fin.elim0 x
  | succ i ih =>
    cases t with
    | leaf s => simp [geometricSubtree] at hp
    | branch s k l r =>
      obtain ⟨hleft, _, hl, hr⟩ := ht
      have joinPaths (hz : p 0 = q 0) (htail : (fun j : Fin i => p j.succ) = fun j => q j.succ) :
          p = q := by
        funext x
        exact Fin.cases hz (fun x => congrFun htail x) x
      cases hpd : p 0 <;> cases hqd : q 0
      · exact joinPaths (hpd.trans hqd.symm)
          (ih l hl _ _ (geometricSubtree_left hpd hp) (geometricSubtree_left hqd hq) hj hj' he)
      · obtain ⟨d, _, rfl⟩ := geometricSubtree_right hqd hq
        have hle := (geometricSubtree_bound_slot l hl i _ (geometricSubtree_left hpd hp)).1
        omega
      · obtain ⟨d, _, rfl⟩ := geometricSubtree_right hpd hp
        have hle := (geometricSubtree_bound_slot l hl i _ (geometricSubtree_left hqd hq)).1
        omega
      · obtain ⟨d, hp', rfl⟩ := geometricSubtree_right hpd hp
        obtain ⟨e, hq', rfl⟩ := geometricSubtree_right hqd hq
        exact joinPaths (hpd.trans hqd.symm) (ih r hr _ _ hp' hq' hj hj' (by omega))

/-- The rank offset and the subproblem encountered before choosing its own pivot. -/
def geometricSubproblem (t : ZenoTree) (i : ℕ) (p : Fin i → Bool) : Option (ℕ × Subproblem) :=
  (geometricSubtree t i p).map fun (offset, u) => (offset, u.root)

private theorem geometricSubproblem_branch (s : Subproblem) (k : ℕ) (l r : ZenoTree)
    (i : ℕ) (p : Fin (i + 1) → Bool) :
    geometricSubproblem (.branch s k l r) (i + 1) p =
      if p 0 then
        (geometricSubproblem r i (fun j => p j.succ)).map (fun (j, child) => (k + j, child))
      else
        geometricSubproblem l i (fun j => p j.succ) := by
  cases hp : p 0 <;> simp only [geometricSubproblem, geometricSubtree, hp, Bool.false_eq_true,
    if_true, if_false, Option.map_map, Function.comp_def]

/-- A geometric subproblem depends only on the priority levels of its ancestors. -/
theorem geometricSubproblem_congr (N : ℕ) (θ : ℝ) (p p' : Priority)
    (i fuel : ℕ) (s : Subproblem) (path : Fin i → Bool)
    (h : ∀ d < s.level + i, ∀ j, p d j = p' d j) :
    geometricSubproblem (buildZenoTree N θ p fuel s) i path =
      geometricSubproblem (buildZenoTree N θ p' fuel s) i path := by
  induction i generalizing fuel s with
  | zero =>
    simp only [geometricSubproblem, geometricSubtree, Option.map_some, root_buildZenoTree]
  | succ i ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      by_cases hstop : (s.candidates N θ).length ≤ 4
      · rw [terminal_of_candidates N θ p _ _ hstop, terminal_of_candidates N θ p' _ _ hstop]
      · have hscore : (fun j => p s.level (s.firstRank + j)) =
            (fun j => p' s.level (s.firstRank + j)) :=
          funext fun j => h s.level (by omega) (s.firstRank + j)
        let cs := s.candidates N θ
        let step := fun (score : ℕ → ℕ) a b => if score b < score a then b else a
        have hstep :
            (fun a b => if p s.level (s.firstRank + b) < p s.level (s.firstRank + a) then b else a) =
            (fun a b => if p' s.level (s.firstRank + b) < p' s.level (s.firstRank + a) then b else a) :=
          congrArg step hscore
        let k := cs.foldl (step (fun j => p' s.level (s.firstRank + j))) (cs.headD 0) + 1
        let w := s.width / 2
        let l : Subproblem := ⟨s.level + 1, s.firstRank, k, s.firstSlot, w⟩
        let r : Subproblem := ⟨s.level + 1, s.firstRank + k, s.count - k,
          s.firstSlot + w, s.width - w⟩
        simp only [buildZenoTree, if_neg hstop, hstep]
        change geometricSubproblem (.branch s k (buildZenoTree N θ p fuel l)
          (buildZenoTree N θ p fuel r)) (i + 1) path =
          geometricSubproblem (.branch s k (buildZenoTree N θ p' fuel l)
            (buildZenoTree N θ p' fuel r)) (i + 1) path
        rw [geometricSubproblem_branch, geometricSubproblem_branch]
        rw [ih fuel l _ (by change ∀ d < s.level + 1 + i, _; intro d hd; apply h; omega),
          ih fuel r _ (by change ∀ d < s.level + 1 + i, _; intro d hd; apply h; omega)]

/-- The same prefix determines the current subproblem in each endpoint of a deletion. -/
theorem pairedGeometricSubproblem_congr {m n i : ℕ} (θ : ℝ) (r : Fin (n + 1))
    (t u : PriorityTable m (n + 1)) (path : Fin i → Bool)
    (hprefix : ∀ d : Fin (Nat.log2 m + 1), d.val < i → t d = u d) :
    let smallPriority := fun (π : PriorityTable m (n + 1)) (d j : ℕ) =>
      if hj : j < n then PriorityTable.priority π d (r.succAbove ⟨j, hj⟩).val else 0
    geometricSubproblem (zenoTree m (n + 1) θ (PriorityTable.priority t)) i path =
      geometricSubproblem (zenoTree m (n + 1) θ (PriorityTable.priority u)) i path ∧
    geometricSubproblem (zenoTree m n θ (smallPriority t)) i path =
      geometricSubproblem (zenoTree m n θ (smallPriority u)) i path := by
  have hp (d : ℕ) (hd : d < i) (j : ℕ) :
      PriorityTable.priority t d j = PriorityTable.priority u d j := by
    unfold PriorityTable.priority
    split_ifs with hf hj
    · rw [hprefix ⟨d, hf⟩ hd]
    · rfl
    · rfl
  change _ ∧ _
  constructor
  · exact geometricSubproblem_congr _ _ _ _ _ _ _ _
      (fun d hd j => hp d (by simpa using hd) j)
  · apply geometricSubproblem_congr
    intro d hd j
    dsimp only
    split_ifs
    · exact hp d (by simpa using hd) _
    · rfl

end Counterexample

noncomputable def counterexampleCentralPotential (x : ℝ) : ℝ :=
  if |x| ≤ 1 / 8 then Real.cos (4 * Real.pi * x) else 0

private theorem potentialDominatesCos (x : ℝ) (hx : |x| ≤ 1 / 4) :
    Real.cos (4 * Real.pi * x) ≤ counterexampleCentralPotential x := by
  unfold counterexampleCentralPotential
  by_cases hband : |x| ≤ 1 / 8
  · rw [if_pos hband]
  · rw [if_neg hband]
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · have h := mul_le_mul_of_nonneg_left (lt_of_not_ge hband).le
          (by positivity : 0 ≤ 4 * Real.pi)
      linarith
    · have h := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4 * Real.pi)
      linarith [Real.pi_pos]

theorem counterexampleCentralPotentialStep (x d u : ℝ) (hx : |x| ≤ 1 / 8)
    (hd : |d| ≤ 1 / 8) (hu : d ^ 2 ≤ u) :
    (1 - 8 * Real.pi ^ 2 * u) * counterexampleCentralPotential x ≤
      (counterexampleCentralPotential (x + d) + counterexampleCentralPotential (x - d)) / 2 := by
  have hplus : |x + d| ≤ 1 / 4 := (abs_add_le x d).trans (by linarith)
  have hminus : |x - d| ≤ 1 / 4 := by
    rw [sub_eq_add_neg]
    exact (abs_add_le x (-d)).trans (by rw [abs_neg]; linarith)
  have hs : 0 ≤ Real.cos (4 * Real.pi * x) := by
    have hp := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (by positivity : 0 ≤ 4 * Real.pi)
    have hn := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (by positivity : 0 ≤ 4 * Real.pi)
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hc : 1 - 8 * Real.pi ^ 2 * u ≤ Real.cos (4 * Real.pi * d) := by
    have hmono := mul_le_mul_of_nonneg_left hu (sq_nonneg Real.pi)
    have hcos := Real.one_sub_sq_div_two_le_cos (x := 4 * Real.pi * d)
    nlinarith only [hmono, hcos]
  rw [counterexampleCentralPotential, if_pos hx]
  calc
    _ ≤ Real.cos (4 * Real.pi * d) * Real.cos (4 * Real.pi * x) :=
      mul_le_mul_of_nonneg_right hc hs
    _ = (Real.cos (4 * Real.pi * (x + d)) + Real.cos (4 * Real.pi * (x - d))) / 2 := by
      rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
      ring
    _ ≤ _ := by linarith [potentialDominatesCos _ hplus, potentialDominatesCos _ hminus]

theorem counterexamplePotentialPower (c : ℝ) (h : ℕ) (hc : 0 ≤ c)
    (hh : 0 < h) (hhalf : c / (h : ℝ) ≤ 1 / 2) :
    Real.exp (-2 * c) ≤ (1 - c / (h : ℝ)) ^ h := by
  let x : ℝ := c / (h : ℝ)
  have hreal : 0 < (h : ℝ) := by exact_mod_cast hh
  have hx : 0 ≤ x := div_nonneg hc hreal.le
  have hav : 0 < 1 + 2 * x := by linarith
  have hbase : Real.exp (-(2 * x)) ≤ 1 - x := by
    rw [Real.exp_neg]
    calc
      _ ≤ (1 + 2 * x)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos _) hav).2 (by linarith [Real.add_one_le_exp (2 * x)])
      _ ≤ 1 - x := by
        rw [← one_div]
        apply (div_le_iff₀ hav).2
        have h' : x ≤ 1 / 2 := hhalf
        nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  change Real.exp (-2 * c) ≤ (1 - x) ^ h
  calc
    Real.exp (-2 * c) = (Real.exp (-(2 * x))) ^ h := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [x]
      field_simp
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hbase _

theorem counterexampleShiftedParameters (k : ℕ) (hk : 0 < k) (θ : ℝ)
    (hθ : 1 / 8 < θ) (hθ' : θ ≤ 1 / 4) :
    let m := 3 * k
    let n := k - 1
    let ε := 2 * θ / (1 - θ)
    2 / 7 < ε ∧ ε ≤ 2 / 3 ∧ ε / (2 + ε) = θ ∧
      n + 1 ≤ denseCeiling m ε ∧ m + n + 1 = 4 * k := by
  let ε : ℝ := 2 * θ / (1 - θ)
  have hden : 0 < 1 - θ := by linarith
  have hε : 2 / 7 < ε := (lt_div_iff₀ hden).2 (by linarith)
  have hε' : ε ≤ 2 / 3 := (div_le_iff₀ hden).2 (by linarith)
  have hεpos : 0 < ε := by linarith
  have hid : ε / (2 + ε) = θ := by
    have hsum : 0 < 2 + ε := by linarith
    apply (div_eq_iff hsum.ne').2
    dsimp only [ε]
    field_simp
    ring
  have hcap : k ≤ denseCeiling (3 * k) ε := by
    apply Nat.le_floor
    apply (le_div_iff₀ (show 0 < 1 + ε by linarith)).2
    push_cast
    calc
      (k : ℝ) * (1 + ε) ≤ (k : ℝ) * 3 :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = 3 * (k : ℝ) := mul_comm _ _
  refine ⟨hε, hε', hid, ?_, ?_⟩
  · change k - 1 + 1 ≤ denseCeiling (3 * k) ε
    omega
  · omega

private theorem dyadicDepth (b : ℕ) (hb : 3 ≤ b) : b + 18 + (2 : ℕ) ^ b ≤ 4 ^ b := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction a with
  | zero => decide
  | succ a ih =>
    change 3 + a + 1 + 18 + (2 : ℕ) ^ (3 + a + 1) ≤ (4 : ℕ) ^ (3 + a + 1)
    rw [pow_succ (2 : ℕ) (3 + a), pow_succ (4 : ℕ) (3 + a)]
    omega

/-- The dyadic subsequence gives an exact threshold with the ambient parameter fixed at 1/4. -/
theorem counterexampleDyadicParameters (b : ℕ) (hb : 3 ≤ b) :
    let h : ℕ := 4 ^ b
    let N : ℕ := 2 ^ h
    let D : ℕ := 2 ^ (b + 4)
    let i := h - (b + 4)
    5 + (2 : ℕ) ^ b + 9 ≤ i ∧
      (N : ℝ) / 2 ^ i = D ∧
      Real.sqrt (logCost N) = (2 : ℝ) ^ b ∧
      4 * Real.sqrt (logCost N) / D = 1 / 4 := by
  let h : ℕ := 4 ^ b
  let N : ℕ := 2 ^ h
  let D : ℕ := 2 ^ (b + 4)
  let i := h - (b + 4)
  have hbnd : b + 18 + (2 : ℕ) ^ b ≤ h := dyadicDepth b hb
  have hb4 : b + 4 ≤ h :=
    (Nat.add_le_add_left (by decide : 4 ≤ 18) b).trans
      ((Nat.le_add_right _ _).trans hbnd)
  have hie : i + (b + 4) = h := Nat.sub_add_cancel hb4
  have hdep : 5 + (2 : ℕ) ^ b + 9 ≤ i := by omega
  have hNreal : (N : ℝ) = (2 : ℝ) ^ h := by simp [N]
  have hDreal : (D : ℝ) = (2 : ℝ) ^ (b + 4) := by simp [D]
  have hnum : (N : ℝ) / 2 ^ i = D := by
    rw [hNreal, hDreal, ← hie, pow_add]
    exact mul_div_cancel_left₀ _ (by positivity)
  have hlog : logCost N = h := by
    unfold logCost
    rw [hNreal, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hroot : Real.sqrt (logCost N) = (2 : ℝ) ^ b := by
    rw [hlog]
    change Real.sqrt (↑((4 : ℕ) ^ b)) = _
    push_cast
    rw [show (4 : ℝ) ^ b = ((2 : ℝ) ^ b) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
  refine ⟨hdep, hnum, hroot, ?_⟩
  rw [hroot, hDreal, pow_add]
  field_simp
  norm_num

private theorem radiusPerturbation {U t L L' θ b b' : ℝ}
    (hU : 0 ≤ U) (ht : 7 / 8 ≤ t) (ht₁ : t ≤ 1) (hL : 0 < L)
    (hLlo : t * L ≤ L') (hLhi : L' ≤ L)
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hΔU : U * (1 - t) ≤ 1)
    (hΔb : |b - b'| ≤ 1) (hband : |b - U| ≤ U * θ / 2) :
    |(U * θ / 2 - |b - U|) / L - (t * U * θ / 2 - |b' - t * U|) / L'| ≤ 4 / L := by
  let A := U * θ / 2 - |b - U|
  let B := t * U * θ / 2 - |b' - t * U|
  let Δ := U * (1 - t)
  change |A / L - B / L'| ≤ 4 / L
  have htpos : 0 < t := by linarith
  have hL' : 0 < L' := (mul_pos htpos hL).trans_le hLlo
  have hΔ : 0 ≤ Δ := mul_nonneg hU (sub_nonneg.mpr ht₁)
  have hA : 0 ≤ A := sub_nonneg.mpr hband
  have hAup : A ≤ U / 2 := by
    dsimp [A]
    nlinarith [abs_nonneg (b - U), mul_le_mul_of_nonneg_left hθ₁ hU]
  have hmove : |(b - U) - (b' - t * U)| ≤ 2 := by
    rw [show (b - U) - (b' - t * U) = (b - b') + -Δ by dsimp [Δ]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg hΔ]; linarith)
  have hdiff : |A - B| ≤ 5 / 2 := by
    rw [show A - B = Δ * θ / 2 + (|b' - t * U| - |b - U|) by dsimp [A, B, Δ]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ Δ * θ / 2), abs_sub_comm |b' - t * U|]
    have h := (abs_abs_sub_abs_le_abs_sub (b - U) (b' - t * U)).trans hmove
    have hΔU' : Δ ≤ 1 := hΔU
    have hd : Δ * θ ≤ 1 := by
      simpa only [one_mul] using mul_le_mul hΔU' hθ₁ hθ (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hratio₁ : L' / L ≤ 1 := (div_le_iff₀ hL).2 (by simpa using hLhi)
  have hratio₂ : t ≤ L' / L := (le_div_iff₀ hL).2 hLlo
  have hratio : 0 ≤ 1 - L' / L := sub_nonneg.mpr hratio₁
  have hcorrection : A * (1 - L' / L) ≤ 1 / 2 := by
    calc
      _ ≤ (U / 2) * (1 - t) :=
        mul_le_mul hAup (by linarith) hratio (by positivity)
      _ = Δ / 2 := by dsimp [Δ]; ring
      _ ≤ _ := by linarith
  rw [show A / L - B / L' = ((A - B) + -(A * (1 - L' / L))) / L' by
    field_simp; ring, abs_div, abs_of_pos hL']
  calc
    _ ≤ 3 / L' := by
      apply div_le_div_of_nonneg_right _ hL'.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (mul_nonneg hA hratio)]
      linarith
    _ ≤ 4 / L := by
      apply (div_le_div_iff₀ hL' hL).2
      nlinarith [mul_le_mul_of_nonneg_right ht hL.le]

theorem candidateRadiiCloseAfterDeletion (N : ℕ) (hN : 8 ≤ N)
    (s small : Subproblem) (hlevel : small.level = s.level) (θ : ℝ)
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hΔb : |(s.count : ℝ) - small.count| ≤ 1)
    (hband : |(s.count : ℝ) - (N : ℝ) / 2 ^ s.level| ≤ ((N : ℝ) / 2 ^ s.level) * θ / 2) :
    |((N : ℝ) / 2 ^ s.level) * s.slack N θ / Real.sqrt (logCost N) -
      (((N - 1 : ℕ) : ℝ) / 2 ^ small.level) * small.slack (N - 1) θ /
        Real.sqrt (logCost (N - 1))| ≤ 4 / Real.sqrt (logCost N) := by
  let U : ℝ := (N : ℝ) / 2 ^ s.level
  let t : ℝ := ((N : ℝ) - 1) / N
  let L := Real.sqrt (logCost N)
  let L' := Real.sqrt (logCost (N - 1))
  have hNr : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hUpos : 0 < U := by dsimp [U]; positivity
  have ht : 7 / 8 ≤ t := (le_div_iff₀ hNpos).2 (by linarith)
  have ht₁ : t ≤ 1 := (div_le_iff₀ hNpos).2 (by linarith)
  have htpos : 0 < t := by linarith
  have hL : 0 < L := Real.sqrt_pos.2
    (Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega)))
  have hLhi : L' ≤ L := by
    apply Real.sqrt_le_sqrt
    exact Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (show 0 < N - 1 by omega))
      (by exact_mod_cast (show N - 1 ≤ N by omega))
  have hU' : ((N - 1 : ℕ) : ℝ) / 2 ^ small.level = t * U := by
    rw [hlevel, Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    dsimp [t, U]
    field_simp
  have hΔ : U * (1 - t) ≤ 1 := by
    rw [show U * (1 - t) = 1 / (2 : ℝ) ^ s.level by dsimp [U, t]; field_simp; ring]
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hsmall : 0 < t * U := mul_pos htpos hUpos
  have hscale (X y : ℝ) (hX : 0 < X) : X * |y / X - 1| = |y - X| := by
    calc
      _ = |X| * |y / X - 1| := by rw [abs_of_pos hX]
      _ = _ := by rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hX.ne', mul_one]
  have hsnum : U * s.slack N θ = U * θ / 2 - |(s.count : ℝ) - U| := by
    change U * (θ / 2 - |(s.count : ℝ) / U - 1|) = _
    rw [mul_sub, hscale _ _ hUpos]
    ring
  have hsmallnum : (t * U) * small.slack (N - 1) θ = (t * U) * θ / 2 - |(small.count : ℝ) - t * U| := by
    unfold Subproblem.slack Subproblem.density margin
    rw [hU']
    rw [mul_sub, hscale _ _ hsmall]
    ring
  change |U * s.slack N θ / L - _| ≤ 4 / L
  rw [hU', hsnum, hsmallnum]
  exact radiusPerturbation hUpos.le ht ht₁ hL (sqrtLogStep N hN) hLhi hθ hθ₁ hΔ hΔb hband

theorem stepTowardCenter (x jump lo hi : ℝ)
    (hjumpLo : lo ≤ jump) (hjumpHi : jump ≤ hi) :
    |if 0 ≤ x then x - jump else x + jump| ≤ max hi (|x| - lo) := by
  have haux (a : ℝ) (ha : 0 ≤ a) : |a - jump| ≤ max hi (a - lo) := by
    apply abs_le.mpr
    constructor
    · have h := le_max_left hi (a - lo)
      linarith
    · have h := le_max_right hi (a - lo)
      linarith
  by_cases hsign : 0 ≤ x
  · simpa [hsign, abs_of_nonneg hsign] using haux x hsign
  · have hneg : x < 0 := lt_of_not_ge hsign
    rw [if_neg hsign, abs_of_neg hneg, show x + jump = -(-x - jump) by ring, abs_neg]
    exact haux (-x) (by linarith)

private theorem steeringBound (x : ℕ → ℝ) (lo hi : ℝ) (hlo : 0 ≤ lo) (n : ℕ)
    (hstep : ∀ i < n, |x (i + 1)| ≤ max hi (|x i| - lo)) :
    |x n| ≤ max hi (|x 0| - (n : ℝ) * lo) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (hstep n (Nat.lt_succ_self n)).trans ?_
    apply max_le (le_max_left _ _)
    have hb := ih (fun i hi => hstep i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    calc
      |x n| - lo ≤ max hi (|x 0| - (n : ℝ) * lo) - lo := sub_le_sub_right hb _
      _ ≤ max hi (|x 0| - (↑(n + 1) : ℝ) * lo) := by
        rcases le_total hi (|x 0| - (n : ℝ) * lo) with h | h
        · rw [max_eq_right h, Nat.cast_add, Nat.cast_one]
          have h' := le_max_right hi (|x 0| - ((n : ℝ) + 1) * lo)
          linarith
        · rw [max_eq_left h]
          exact (sub_le_self hi hlo).trans (le_max_left _ _)

/-- A sequence of favorable splits steers the normalized density into the final pivot band. -/
theorem counterexampleSteeringPhase (s : ℕ) (hs : 6 ≤ s)
    (x jump : ℕ → ℝ) (hstart : |x 0| ≤ 1 / 8)
    (hjump : ∀ i < s, 3 / (8 * (s : ℝ)) ≤ jump i ∧ jump i ≤ 3 / (4 * (s : ℝ)))
    (hstep : ∀ i < s, x (i + 1) = if 0 ≤ x i then x i - jump i else x i + jump i) :
    (∀ i ≤ s, |x i| ≤ 1 / 8) ∧ |x s| ≤ 3 / (4 * (s : ℝ)) := by
  have hsreal : (6 : ℝ) ≤ s := by exact_mod_cast hs
  let lo : ℝ := 3 / (8 * (s : ℝ))
  let hi : ℝ := 3 / (4 * (s : ℝ))
  have hlo : 0 ≤ lo := by dsimp [lo]; positivity
  have hhi : hi ≤ 1 / 8 := by
    dsimp [hi]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have ho (i : ℕ) (hi' : i < s) : |x (i + 1)| ≤ max hi (|x i| - lo) := by
    rw [hstep i hi']
    exact stepTowardCenter (x i) (jump i) lo hi (hjump i hi').1 (hjump i hi').2
  constructor
  · intro i his
    refine (steeringBound x lo hi hlo i (fun j hj => ho j (hj.trans_le his))).trans ?_
    exact max_le hhi ((sub_le_self _ (by positivity)).trans hstart)
  · refine (steeringBound x lo hi hlo s ho).trans ?_
    apply max_le le_rfl
    have hcancel : (s : ℝ) * lo = 3 / 8 := by
      dsimp [lo]
      have hs0 : (s : ℝ) ≠ 0 := by positivity
      field_simp
    have hhipos : 0 ≤ hi := by dsimp [hi]; positivity
    linarith only [hstart, hcancel, hhipos]

end OnlineListLabeling

/- Counterexamples/ShiftedCost.lean -/
open scoped BigOperators

namespace OnlineListLabeling
namespace Counterexample

private theorem expectationPush {α β : Type} [Fintype α] (p : PMF α) (g : α → β)
    (f : β → ℝ) (s : Finset β) (hs : ∀ a, g a ∈ s) :
    (∑ b ∈ s, ((p.map g) b).toReal * f b) = expectation p (f ∘ g) := by
  classical
  unfold expectation
  simp only [PMF.map_apply, tsum_fintype]
  have hfinite (b : β) (a : α) : (if b = g a then p a else 0) ≠ ⊤ := by
    split <;> simp [PMF.apply_ne_top]
  simp_rw [ENNReal.toReal_sum (fun a _ => hfinite _ a), Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [apply_ite, Finset.sum_ite_eq', hs a]

private theorem expectationMapOfEq {α β γ : Type} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) (g : α → γ) (h : β → γ) (cost : γ → ℝ)
    (he : p.map g = q.map h) :
    expectation p (cost ∘ g) = expectation q (cost ∘ h) := by
  classical
  let s := Finset.univ.image g ∪ Finset.univ.image h
  calc
    _ = ∑ b ∈ s, ((p.map g) b).toReal * cost b :=
      (expectationPush p g cost s (by intro a; simp [s])).symm
    _ = ∑ b ∈ s, ((q.map h) b).toReal * cost b := by rw [he]
    _ = _ := expectationPush q h cost s (by intro a; simp [s])

private theorem expectationMap {α β : Type} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    expectation (p.map g) f = expectation p (f ∘ g) :=
  expectationPush p g f Finset.univ (by simp)

private theorem expectationBind {α β : Type} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → PMF β) (f : β → ℝ) :
    expectation (p.bind g) f = expectation p (fun a => expectation (g a) f) := by
  unfold expectation
  simp only [PMF.bind_apply, tsum_fintype]
  have hfinite (b : β) (a : α) : p a * g a b ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp_rw [ENNReal.toReal_sum (fun a _ => hfinite _ a), ENNReal.toReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, Finset.mul_sum]

private theorem uniformExpectation {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    expectation (PMF.uniformOfFintype α) f = mean f := by
  simp only [expectation, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, mean, div_eq_mul_inv]
  exact mul_comm _ _

/-- The shifted cost expressed directly as an average over offsets and priority tables. -/
noncomputable def shiftedMeanCost (m n : ℕ) (ε : ℝ) (r : Fin (n + 1)) : ℝ :=
  mean fun q : Fin (m + 1) =>
    mean fun t : PriorityTable (2 * m) (m + n + 1) =>
      let a := cropShift q (zenoPair (2 * m) (m + n) (ε / (2 + ε)) (liftedRank q r) t)
      (editCost r a.1 a.2 : ℝ)

/-- A surviving ambient rank in the crop remains a charged rank for an edit at real rank zero. -/
theorem cropShift_movesAtZero {m n : ℕ} (q : Fin (m + 1)) (i : Fin n) (a : LayoutPair (m + n))
    (hs : q.val ≤ a.1 ⟨q.val + i.val, by have := q.isLt; have := i.isLt; omega⟩)
    (hl : q.val ≤ a.2 ⟨q.val + i.val + 1, by have := q.isLt; have := i.isLt; omega⟩)
    (hmoves : a.1 ⟨q.val + i.val, by have := q.isLt; have := i.isLt; omega⟩ ≠
      a.2 ⟨q.val + i.val + 1, by have := q.isLt; have := i.isLt; omega⟩) :
    (cropShift q a).1 i ≠ (cropShift q a).2 ((0 : Fin (n + 1)).succAbove i) := by
  intro he
  rw [Fin.succAbove_zero] at he
  change a.1 ⟨q.val + i.val, _⟩ - q.val = a.2 ⟨q.val + (i.val + 1), _⟩ - q.val at he
  have hi : (⟨q.val + (i.val + 1), by have := q.isLt; have := i.isLt; omega⟩ : Fin (m + n + 1)) =
      ⟨q.val + i.val + 1, by have := q.isLt; have := i.isLt; omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [hi] at he
  exact hmoves (by omega)

theorem insertCost_eq_shiftedMeanCost {m n ceiling : ℕ} {ε : ℝ}
    (A : HistoryIndependent m ceiling) (hA : Realizes A (fun k r => shiftedZenoLaw m k ε r))
    (h : n + 1 ≤ ceiling) (r : Fin (n + 1)) :
    A.insertCost h r = shiftedMeanCost m n ε r := by
  let Q := Fin (m + 1)
  let T := PriorityTable (2 * m) (m + n + 1)
  let qLaw := PMF.uniformOfFintype Q
  let tLaw := PMF.uniformOfFintype T
  let sample := qLaw.bind (fun q => tLaw.map (fun t => (q, t)))
  let layout : Q × T → LayoutPair n := fun qt =>
    cropShift qt.1 (zenoPair (2 * m) (m + n) (ε / (2 + ε)) (liftedRank qt.1 r) qt.2)
  let cost : LayoutPair n → ℝ := fun a => editCost r a.1 a.2
  have he : sample.map layout = shiftedZenoLaw m n ε r := by
    unfold sample shiftedZenoLaw zenoLaw
    rw [PMF.map_bind]
    congr 1
    funext q
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  calc
    A.insertCost h r = expectation sample (cost ∘ layout) :=
      expectationMapOfEq (A.insertion n h r).joint sample toRawPair layout cost ((hA n h r).trans he.symm)
    _ = shiftedMeanCost m n ε r := by
      unfold sample shiftedMeanCost
      rw [expectationBind]
      simp only [expectationMap, qLaw, tLaw, uniformExpectation]
      rfl

private theorem shiftedLowerBoundDominates (c K B : ℝ) (hc : 0 < c) :
    ∀ᶠ h : ℕ in Filter.atTop,
      B * (h : ℝ) * Real.sqrt h <
        c * ((2 : ℝ) ^ h / Real.sqrt h) * Real.exp (-K * Real.sqrt h) := by
  let a := Real.log 2 / 2
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hcoef : 0 < c * a ^ 3 := by positivity
  obtain ⟨H, hH⟩ := exists_nat_gt (max 1 (max ((K / a) ^ 2) (6 * B / (c * a ^ 3))))
  refine Filter.eventually_atTop.2 ⟨H, fun h hge => ?_⟩
  let x : ℝ := h
  have hHh : (H : ℝ) ≤ x := by
    change (H : ℝ) ≤ (h : ℝ)
    exact_mod_cast hge
  have hx : max 1 (max ((K / a) ^ 2) (6 * B / (c * a ^ 3))) < x := hH.trans_le hHh
  have hx₁ : 1 < x := (le_max_left _ _).trans_lt hx
  have hxpos : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hsK : K / a ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le ((le_max_left _ _).trans ((le_max_right _ _).trans hx.le))
  have hexpBound : K * Real.sqrt x ≤ a * x := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).1 hsK) hs.le
    rw [mul_comm (Real.sqrt x) a, mul_assoc, ← pow_two, Real.sq_sqrt hxpos.le] at h
    exact h
  have hbig : 6 * B < x * (c * a ^ 3) :=
    (div_lt_iff₀ hcoef).1 ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hx))
  have hpow : (2 : ℝ) ^ h = Real.exp (Real.log 2 * x) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [← mul_div_assoc, div_mul_eq_mul_div, lt_div_iff₀ hs]
  change B * x * Real.sqrt x * Real.sqrt x <
    (c * (2 : ℝ) ^ h) * Real.exp (-K * Real.sqrt x)
  calc
    _ = B * x ^ 2 := by
      rw [mul_assoc (B * x), ← pow_two, Real.sq_sqrt hxpos.le]
      ring
    _ < c * ((a * x) ^ 3 / 6) := by
      have h := mul_lt_mul_of_pos_right hbig (sq_pos_of_pos hxpos)
      nlinarith only [h]
    _ ≤ c * Real.exp (a * x) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hxpos.le) 3
    _ ≤ _ := by
      rw [hpow, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply Real.exp_le_exp.mpr
      dsimp [a] at hexpBound ⊢
      linarith only [hexpBound]

/--
A lower bound of the stated size for the exact shifted law contradicts the published
Theorem 14, including its history-independent realization and occupancy threshold.
-/
theorem not_denseBound_of_shiftedLowerBound (c K : ℝ) (hc : 0 < c)
    (hlower : ∃ᶠ h : ℕ in Filter.atTop,
      ∃ ε : ℝ, 2 / 7 ≤ ε ∧ ε ≤ 2 / 3 ∧
        c * ((2 : ℝ) ^ h / Real.sqrt h) * Real.exp (-K * Real.sqrt h) ≤
          shiftedMeanCost (3 * 2 ^ (h - 2)) (2 ^ (h - 2) - 1) ε 0) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∃ A : HistoryIndependent m (denseCeiling m ε), A.symmetric ∧
          Realizes A (fun n r => shiftedZenoLaw m n ε r) ∧
          ∀ (n : ℕ) (h : n + 1 ≤ denseCeiling m ε) (r : Fin (n + 1)), n₀ ≤ n + 1 →
            A.insertCost h r ≤ C / ε * logThreeHalves m ∧
            A.deleteCost h r ≤ C / ε * logThreeHalves m) := by
  rintro ⟨C, hC, n₀, hn₀, hclaim⟩
  have hgrowth := shiftedLowerBoundDominates c K (C * (7 / 2)) hc
  obtain ⟨h, ⟨ε, hεlow, hεhigh, hcostlow⟩, hheight, hlarge⟩ :=
    (hlower.and_eventually ((Filter.eventually_ge_atTop (n₀ + 2)).and hgrowth)).exists
  let k : ℕ := 2 ^ (h - 2)
  let m : ℕ := 3 * k
  let n : ℕ := k - 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hn : n + 1 = k := by dsimp [n]; omega
  have hnk : n₀ ≤ k := by
    dsimp only [k]
    have ht : h - 2 < 2 ^ (h - 2) := Nat.lt_two_pow_self
    exact (show n₀ ≤ h - 2 by omega).trans ht.le
  have hε : 0 < ε := by linarith
  have hε₁ : ε < 1 := by linarith
  have hcap : n + 1 ≤ denseCeiling m ε := by
    rw [hn]
    apply Nat.le_floor
    apply (le_div_iff₀ (show 0 < 1 + ε by positivity)).2
    change (k : ℝ) * (1 + ε) ≤ ((3 * k : ℕ) : ℝ)
    push_cast
    exact (mul_le_mul_of_nonneg_left (show 1 + ε ≤ 3 by linarith) (Nat.cast_nonneg k)).trans_eq
      (mul_comm _ _)
  obtain ⟨A, _, hreal, hbound⟩ := hclaim m ε hε hε₁
  have hcost := (hbound n hcap 0 (hn ▸ hnk)).1
  rw [insertCost_eq_shiftedMeanCost A hreal hcap] at hcost
  have hm₂ : 2 ≤ m := by dsimp [m]; omega
  have hmpow : m ≤ 2 ^ h := by
    have he : 2 ^ h = k * 4 := by
      conv_lhs => rw [show h = h - 2 + 2 by omega]
      rw [pow_add]
      rfl
    rw [he]
    dsimp only [m]
    omega
  have hb : (1 : ℝ) < 2 := by norm_num
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogpos : 0 ≤ logCost m := Real.logb_nonneg hb
    (by exact_mod_cast (show 1 ≤ m by omega))
  have hlog : logCost m ≤ h := by
    have he := Real.logb_le_logb_of_le hb hmpos (show (m : ℝ) ≤ (2 : ℝ) ^ h by exact_mod_cast hmpow)
    rwa [Real.logb_pow, Real.logb_self_eq_one hb, mul_one] at he
  have hlogThree : logThreeHalves m ≤ (h : ℝ) * Real.sqrt h :=
    mul_le_mul hlog (Real.sqrt_le_sqrt hlog) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hfrac : C / ε ≤ C * (7 / 2) := by
    apply (div_le_iff₀ hε).2
    have he := mul_le_mul_of_nonneg_left hεlow hC.le
    nlinarith only [he]
  have hupper : C / ε * logThreeHalves m ≤ C * (7 / 2) * (h : ℝ) * Real.sqrt h := by
    rw [mul_assoc]
    exact mul_le_mul hfrac hlogThree
      (mul_nonneg hlogpos (Real.sqrt_nonneg _)) (by positivity)
  exact (not_le_of_gt hlarge) (hcostlow.trans (hcost.trans hupper))

end Counterexample
end OnlineListLabeling

/- Counterexamples/ConditionalSurvival.lean -/
open scoped BigOperators

namespace OnlineListLabeling
namespace Counterexample

theorem mean_bool (g : Bool → ℝ) : mean g = (g false + g true) / 2 := by
  unfold mean
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide,
    Finset.sum_pair (by decide), Fintype.card_bool]
  norm_num

private theorem mean_const_sub {α : Type} [Fintype α] [Nonempty α] (z : ℝ) (g : α → ℝ) :
    mean (fun a => z - g a) = z - mean g := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  unfold mean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
    mul_comm (↑(Fintype.card α) : ℝ) z, mul_div_cancel_right₀ _ hc]

/--
One priority level of the joint process. It loses the central potential when the two
minimum-priority pivots disagree. The disagreement costs at most its probability.
-/
theorem pairedPotentialStep {α : Type} [LinearOrder α] [Fintype α]
    (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty) (x u : ℝ)
    (hx : |x| ≤ 1 / 8) (jump : Equiv.Perm α → ℝ)
    (hd : ∀ π, |jump π| ≤ 1 / 8) (hu : ∀ π, jump π ^ 2 ≤ u) :
    (1 - 8 * Real.pi ^ 2 * u) * counterexampleCentralPotential x -
        ((s ∪ t) \ (s ∩ t)).card / ((s ∪ t).card : ℝ) ≤
      mean (fun π : Equiv.Perm α => mean (fun b : Bool =>
        if pivot s hs π = pivot t ht π then
          counterexampleCentralPotential (if b then x + jump π else x - jump π)
        else 0)) := by
  let z := (1 - 8 * Real.pi ^ 2 * u) * counterexampleCentralPotential x
  let bad : Equiv.Perm α → ℝ := fun π => if pivot s hs π ≠ pivot t ht π then 1 else 0
  let f : Equiv.Perm α → ℝ := fun π => mean (fun b : Bool =>
    if pivot s hs π = pivot t ht π then
      counterexampleCentralPotential (if b then x + jump π else x - jump π)
    else 0)
  have hpoint (π : Equiv.Perm α) : z - bad π ≤ f π := by
    have hstep := counterexampleCentralPotentialStep x (jump π) u hx (hd π) (hu π)
    dsimp only [bad, f]
    rw [mean_bool]
    by_cases hp : pivot s hs π = pivot t ht π
    · simpa [hp, z, add_comm] using hstep
    · have hpot (v : ℝ) : counterexampleCentralPotential v ≤ 1 := by
        unfold counterexampleCentralPotential
        split
        · exact Real.cos_le_one _
        · norm_num
      have hz : z ≤ 1 := hstep.trans (by linarith [hpot (x + jump π), hpot (x - jump π)])
      simpa [hp] using sub_nonpos.mpr hz
  change z - _ ≤ mean f
  calc
    _ ≤ z - mean bad := sub_le_sub_left (meanPivotDisagreement_le s t hs ht) _
    _ = mean (fun π => z - bad π) := (mean_const_sub z bad).symm
    _ ≤ _ := mean_mono hpoint

theorem geometricLossSum_le (B : ℝ) (hB : 0 ≤ B) (gap steps : ℕ) :
    (∑ i ∈ Finset.range steps, B / (2 : ℝ) ^ (gap + (steps - i))) ≤
      B / (2 : ℝ) ^ gap := by
  induction steps with
  | zero => exact div_nonneg hB (by positivity)
  | succ steps ih =>
    rw [Finset.sum_range_succ, show gap + (steps + 1 - steps) = gap + 1 by omega]
    have hsum :
        (∑ i ∈ Finset.range steps, B / (2 : ℝ) ^ (gap + (steps + 1 - i))) =
          (1 / 2 : ℝ) * ∑ i ∈ Finset.range steps, B / (2 : ℝ) ^ (gap + (steps - i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < steps := Finset.mem_range.mp hi
      rw [show gap + (steps + 1 - i) = gap + (steps - i) + 1 by omega, pow_succ]
      ring
    rw [hsum, pow_succ]
    linarith only [ih, show B / ((2 : ℝ) ^ gap * 2) = (1 / 2 : ℝ) * (B / 2 ^ gap) by ring]

/-- An early stretch of the coupled walk has a positive surviving mass when its losses decay
geometrically with the distance to the final depth. -/
theorem finiteSurvivalLowerBound {α : Type} [Fintype α] [Nonempty α]
    (f : (i : ℕ) → (Fin i → α) → ℝ) (c B : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h steps gap : ℕ) (hh : 0 < h) (hsteps : steps ≤ h) (hhalf : c / (h : ℝ) ≤ 1 / 2)
    (hf0 : 0 ≤ mean (f 0))
    (hstep : ∀ i (p : Fin i → α),
      (1 - c / (h : ℝ)) * f i p - B / (2 : ℝ) ^ (gap + (steps - i)) ≤
        mean (fun a : α => f (i + 1) (Fin.snoc p a))) :
    Real.exp (-2 * c) * mean (f 0) - B / (2 : ℝ) ^ gap ≤ mean (f steps) := by
  have hρ : 0 ≤ 1 - c / (h : ℝ) ∧ 1 - c / (h : ℝ) ≤ 1 :=
    ⟨by linarith, sub_le_self _ (by positivity)⟩
  have hpow : Real.exp (-2 * c) ≤ (1 - c / (h : ℝ)) ^ steps :=
    (counterexamplePotentialPower c h hc hh hhalf).trans (pow_le_pow_of_le_one hρ.1 hρ.2 hsteps)
  calc
    _ ≤ (1 - c / (h : ℝ)) ^ steps * mean (f 0) -
        ∑ i ∈ Finset.range steps, B / (2 : ℝ) ^ (gap + (steps - i)) :=
      sub_le_sub (mul_le_mul_of_nonneg_right hpow hf0) (geometricLossSum_le B hB gap steps)
    _ ≤ _ := by
      simpa only [Finset.prod_const, Finset.card_range] using
        finiteHistoryLowerBound f (fun _ => 1 - c / (h : ℝ))
          (fun i => B / (2 : ℝ) ^ (gap + (steps - i))) (fun _ => hρ)
          (fun _ => by positivity) hstep steps

/-- Distinct moved ranks charged by paths give a lower bound on the exact shifted-law cost. -/
theorem shiftedMeanCost_ge_pathCharges (m n : ℕ) (ε : ℝ) (r : Fin (n + 1)) (depth : ℕ)
    (good : (Fin (m + 1) × PriorityTable (2 * m) (m + n + 1)) → (Fin depth → Bool) → Prop)
    [∀ qt p, Decidable (good qt p)]
    (charge : (qt : Fin (m + 1) × PriorityTable (2 * m) (m + n + 1)) →
      {p : Fin depth → Bool // good qt p} → Fin n)
    (hinj : ∀ qt, Function.Injective (charge qt))
    (hmove : ∀ qt p,
      let a := cropShift qt.1
        (zenoPair (2 * m) (m + n) (ε / (2 + ε)) (liftedRank qt.1 r) qt.2)
      a.1 (charge qt p) ≠ a.2 (r.succAbove (charge qt p))) :
    (2 : ℝ) ^ depth * (mean fun qt => mean (fun p => if good qt p then (1 : ℝ) else 0)) ≤
      shiftedMeanCost m n ε r := by
  let pair := fun (qt : Fin (m + 1) × PriorityTable (2 * m) (m + n + 1)) =>
    cropShift qt.1 (zenoPair (2 * m) (m + n) (ε / (2 + ε)) (liftedRank qt.1 r) qt.2)
  have h := pathCharges_bound r pair good charge hinj hmove
  rw [mean_prod (fun qt => (editCost r (pair qt).1 (pair qt).2 : ℝ))] at h
  exact h

end Counterexample
end OnlineListLabeling

/- Counterexamples/PairedZeno.lean -/
open scoped BigOperators

namespace OnlineListLabeling
namespace Counterexample

/-- Translate an exclusive rank boundary through deletion of rank r. -/
def eraseBoundary (r k : ℕ) := if r < k then k - 1 else k

theorem eraseBoundary_mono (r : ℕ) : Monotone (eraseBoundary r) := by
  intro i j h
  unfold eraseBoundary
  split_ifs <;> omega

theorem eraseBoundary_succAbove {n : ℕ} (r : Fin (n + 1)) (i : Fin n) :
    eraseBoundary r.val (r.succAbove i).val = i.val := by
  by_cases h : i.castSucc < r
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    change eraseBoundary r.val i.val = i.val
    have h' : i.val < r.val := h
    simp [eraseBoundary, show ¬r.val < i.val by omega]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change eraseBoundary r.val (i.val + 1) = i.val
    have h' : r.val ≤ i.val := le_of_not_gt h
    simp [eraseBoundary, show r.val < i.val + 1 by omega]

theorem eraseBoundary_mem_Ico {r j a b : ℕ} (hj : j ≠ r) :
    a ≤ j ∧ j < b ↔ eraseBoundary r a ≤ eraseBoundary r j ∧ eraseBoundary r j < eraseBoundary r b := by
  unfold eraseBoundary
  split_ifs <;> omega

/-- Two subproblems occupy the same slots, and their rank intervals differ by the edit. -/
structure ErasedInterval {n : ℕ} (r : Fin (n + 1)) (large small : Subproblem) : Prop where
  start : small.firstRank = eraseBoundary r.val large.firstRank
  finish : small.firstRank + small.count = eraseBoundary r.val (large.firstRank + large.count)
  bound : large.firstRank + large.count ≤ n + 1
  level : small.level = large.level
  firstSlot : small.firstSlot = large.firstSlot
  width : small.width = large.width

theorem ErasedInterval.smallBound {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) : small.firstRank + small.count ≤ n := by
  rw [e.finish]
  refine (eraseBoundary_mono _ e.bound).trans_eq ?_
  simp [eraseBoundary, r.isLt]

theorem ErasedInterval.countBounds {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) : small.count ≤ large.count ∧ large.count ≤ small.count + 1 := by
  have h := e.finish
  rw [e.start] at h
  unfold eraseBoundary at h
  split_ifs at h <;> omega

theorem ErasedInterval.counts_close {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) : |(large.count : ℝ) - small.count| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := e.countBounds
  have h₁' : (small.count : ℝ) ≤ large.count := by exact_mod_cast h₁
  have h₂' : (large.count : ℝ) ≤ (small.count : ℝ) + 1 := by exact_mod_cast h₂
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem ErasedInterval.notContaining_count {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small)
    (hout : r.val < large.firstRank ∨ large.firstRank + large.count ≤ r.val) :
    small.count = large.count := by
  have h := e.finish
  rw [e.start] at h
  unfold eraseBoundary at h
  split_ifs at h <;> omega

theorem ErasedInterval.root (m n : ℕ) (r : Fin (n + 1)) :
    ErasedInterval r ⟨0, 0, n + 1, 0, m⟩ ⟨0, 0, n, 0, m⟩ := by
  refine ⟨by simp [eraseBoundary], ?_, by simp, rfl, rfl, rfl⟩
  simp [eraseBoundary, r.isLt]

def leftSubproblem (s : Subproblem) (k : ℕ) : Subproblem :=
  ⟨s.level + 1, s.firstRank, k, s.firstSlot, s.width / 2⟩

def rightSubproblem (s : Subproblem) (k : ℕ) : Subproblem :=
  ⟨s.level + 1, s.firstRank + k, s.count - k, s.firstSlot + s.width / 2, s.width - s.width / 2⟩

theorem ErasedInterval.split {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) {kl ks : ℕ}
    (hl : kl ≤ large.count) (hs : ks ≤ small.count)
    (hp : small.firstRank + ks = eraseBoundary r.val (large.firstRank + kl)) :
    ErasedInterval r (leftSubproblem large kl) (leftSubproblem small ks) ∧
      ErasedInterval r (rightSubproblem large kl) (rightSubproblem small ks) := by
  constructor
  · exact ⟨e.start, hp, (Nat.add_le_add_left hl _).trans e.bound,
      congrArg (· + 1) e.level, e.firstSlot, congrArg (· / 2) e.width⟩
  · have hlend : large.firstRank + kl + (large.count - kl) = large.firstRank + large.count := by omega
    have hsend : small.firstRank + ks + (small.count - ks) = small.firstRank + small.count := by omega
    refine ⟨hp, ?_, ?_, congrArg (· + 1) e.level, ?_, ?_⟩
    · simpa only [rightSubproblem, hlend, hsend] using e.finish
    · simpa only [rightSubproblem, hlend] using e.bound
    · simp [rightSubproblem, e.firstSlot, e.width]
    · simp [rightSubproblem, e.width]

private theorem candidate_lt_count {s : Subproblem} {N j : ℕ} {θ : ℝ}
    (hj : j ∈ s.candidates N θ) : j < s.count := by
  unfold Subproblem.candidates at hj
  exact List.mem_range.mp (List.mem_filter.mp hj).1

private theorem candidate_nodup (s : Subproblem) (N : ℕ) (θ : ℝ) :
    (s.candidates N θ).Nodup := by
  unfold Subproblem.candidates
  exact List.nodup_range.filter _

/-- Native candidate ranks with the subproblem's starting offset included. -/
noncomputable def nativeWindow (N : ℕ) (θ : ℝ) (s : Subproblem)
    (bound : s.firstRank + s.count ≤ N) : Finset (Fin N) :=
  (s.candidates N θ).toFinset.attach.map
    ⟨fun j => ⟨s.firstRank + j.val, by
        have hj := candidate_lt_count (List.mem_toFinset.mp j.property)
        omega⟩,
      fun x y he => Subtype.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩

theorem nativeWindow_card (N : ℕ) (θ : ℝ) (s : Subproblem) (h : s.firstRank + s.count ≤ N) :
    (nativeWindow N θ s h).card = (s.candidates N θ).length := by
  simp only [nativeWindow, Finset.card_map, Finset.card_attach,
    List.toFinset_card_of_nodup (candidate_nodup s N θ)]

theorem mem_nativeWindow {N : ℕ} {θ : ℝ} {s : Subproblem} {h : s.firstRank + s.count ≤ N}
    (j : Fin N) :
    j ∈ nativeWindow N θ s h ↔
      ∃ k ∈ s.candidates N θ, j.val = s.firstRank + k := by
  constructor
  · intro hj
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hj
    exact ⟨k.val, List.mem_toFinset.mp k.property, (congrArg Fin.val hk).symm⟩
  · rintro ⟨k, hk, he⟩
    exact Finset.mem_map.mpr ⟨⟨k, List.mem_toFinset.mpr hk⟩, Finset.mem_attach _ _,
      Fin.ext he.symm⟩

/-- The smaller window represented in the larger set of rank identities. -/
noncomputable def erasedWindow {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (θ : ℝ) : Finset (Fin (n + 1)) :=
  (nativeWindow n θ small e.smallBound).map r.succAboveOrderEmb.toEmbedding

theorem erasedWindow_card {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (θ : ℝ) :
    (erasedWindow e θ).card = (small.candidates n θ).length := by
  rw [erasedWindow, Finset.card_map, nativeWindow_card]

theorem mem_erasedWindow {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (θ : ℝ) (j : Fin (n + 1)) :
    j ∈ erasedWindow e θ ↔ j ≠ r ∧ ∃ k ∈ small.candidates n θ,
      eraseBoundary r.val j.val = small.firstRank + k := by
  constructor
  · intro hj
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hj
    change r.succAbove i = j at he
    subst j
    refine ⟨Fin.succAbove_ne _ _, ?_⟩
    rw [eraseBoundary_succAbove]
    exact (mem_nativeWindow i).1 hi
  · rintro ⟨hne, hk⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [eraseBoundary_succAbove] at hk
    exact Finset.mem_map.mpr ⟨i, (mem_nativeWindow i).2 hk, rfl⟩

theorem ErasedInterval.commonPivot_splits {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (θ : ℝ) {j : Fin (n + 1)}
    (hj : j ∈ nativeWindow (n + 1) θ large e.bound) (hj' : j ∈ erasedWindow e θ) :
    ∃ kl ∈ large.candidates (n + 1) θ, ∃ ks ∈ small.candidates n θ,
      j.val = large.firstRank + kl ∧ eraseBoundary r.val j.val = small.firstRank + ks ∧
      ErasedInterval r (leftSubproblem large (kl + 1)) (leftSubproblem small (ks + 1)) ∧
      ErasedInterval r (rightSubproblem large (kl + 1)) (rightSubproblem small (ks + 1)) := by
  obtain ⟨kl, hkl, hl⟩ := (mem_nativeWindow j).1 hj
  obtain ⟨hne, ks, hks, hs⟩ := (mem_erasedWindow e θ j).1 hj'
  refine ⟨kl, hkl, ks, hks, hl, hs, e.split (candidate_lt_count hkl) (candidate_lt_count hks) ?_⟩
  have hne' : j.val ≠ r.val := fun hv => hne (Fin.ext hv)
  rw [← Nat.add_assoc, ← Nat.add_assoc, ← hl, ← hs]
  unfold eraseBoundary
  split_ifs <;> omega

def retainedPriority {n : ℕ} (r : Fin (n + 1)) (p : Priority) : Priority :=
  fun d j => if hj : j < n then p d (r.succAbove ⟨j, hj⟩).val else 0

private theorem fold_eq_pivotLocal {N M : ℕ} (s : Subproblem)
    (hb : s.firstRank + s.count ≤ N) (θ : ℝ) (π : Equiv.Perm (Fin M))
    (L : Fin N ↪ Fin M) (score : ℕ → ℕ)
    (hscore : ∀ i : Fin N, score i.val = (π (L i)).val)
    (x : ℕ) (hx : x ∈ s.candidates N θ) (i : Fin N) (hi : i.val = s.firstRank + x)
    (hs : ((nativeWindow N θ s hb).map L).Nonempty)
    (hp : pivot ((nativeWindow N θ s hb).map L) hs π = L i) :
    (s.candidates N θ).foldl
      (fun a b => if score (s.firstRank + b) < score (s.firstRank + a) then b else a)
      ((s.candidates N θ).headD 0) = x := by
  apply pivotFoldOfUniqueMinimum _ _ _ hx
  intro b hb' hbx
  let j : Fin N := ⟨s.firstRank + b, by have := candidate_lt_count hb'; omega⟩
  have hj : j ∈ nativeWindow N θ s hb := (mem_nativeWindow j).2 ⟨b, hb', rfl⟩
  have hL : L j ∈ (nativeWindow N θ s hb).map L := Finset.mem_map_of_mem L hj
  have hle := pivot_le _ hs π hL
  rw [hp] at hle
  have hneq : i ≠ j := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = s.firstRank + b at hv
    omega
  have hlt : π (L i) < π (L j) := lt_of_le_of_ne hle (π.injective.ne (L.injective.ne hneq))
  have hv : (π (L i)).val < (π (L j)).val := hlt
  rw [← hscore i, ← hscore j, hi] at hv
  exact hv

private theorem build_split_of_fold (N : ℕ) (θ : ℝ) (p : Priority) (fuel : ℕ) (s : Subproblem)
    (hsize : 4 < (s.candidates N θ).length) {k : ℕ}
    (hfold : (s.candidates N θ).foldl
      (fun a b => if p s.level (s.firstRank + b) < p s.level (s.firstRank + a) then b else a)
      ((s.candidates N θ).headD 0) = k) :
    buildZenoTree N θ p (fuel + 1) s =
      .branch s (k + 1) (buildZenoTree N θ p fuel (leftSubproblem s (k + 1)))
        (buildZenoTree N θ p fuel (rightSubproblem s (k + 1))) := by
  simp only [buildZenoTree, if_neg (not_le_of_gt hsize), hfold, leftSubproblem, rightSubproblem]

/-- When the minimum priority has the same surviving identity, both actual builders split there. -/
theorem commonPivot_build_splits {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (θ : ℝ) (p : Priority) (π : Equiv.Perm (Fin (n + 1)))
    (hscore : ∀ j : Fin (n + 1), p large.level j.val = (π j).val)
    (hsize : 4 < (large.candidates (n + 1) θ).length)
    (hsize' : 4 < (small.candidates n θ).length)
    (hl : (nativeWindow (n + 1) θ large e.bound).Nonempty) (hs : (erasedWindow e θ).Nonempty)
    (hp : pivot (nativeWindow (n + 1) θ large e.bound) hl π = pivot (erasedWindow e θ) hs π)
    (fuel : ℕ) :
    ∃ kl ∈ large.candidates (n + 1) θ, ∃ ks ∈ small.candidates n θ,
      (pivot (nativeWindow (n + 1) θ large e.bound) hl π).val = large.firstRank + kl ∧
      eraseBoundary r.val (pivot (nativeWindow (n + 1) θ large e.bound) hl π).val = small.firstRank + ks ∧
      ErasedInterval r (leftSubproblem large (kl + 1)) (leftSubproblem small (ks + 1)) ∧
      ErasedInterval r (rightSubproblem large (kl + 1)) (rightSubproblem small (ks + 1)) ∧
      buildZenoTree (n + 1) θ p (fuel + 1) large =
        .branch large (kl + 1) (buildZenoTree (n + 1) θ p fuel (leftSubproblem large (kl + 1)))
          (buildZenoTree (n + 1) θ p fuel (rightSubproblem large (kl + 1))) ∧
      buildZenoTree n θ (retainedPriority r p) (fuel + 1) small =
        .branch small (ks + 1) (buildZenoTree n θ (retainedPriority r p) fuel (leftSubproblem small (ks + 1)))
          (buildZenoTree n θ (retainedPriority r p) fuel (rightSubproblem small (ks + 1))) := by
  let j := pivot (nativeWindow (n + 1) θ large e.bound) hl π
  have hj : j ∈ nativeWindow (n + 1) θ large e.bound := pivot_mem _ _ _
  have hj' : j ∈ erasedWindow e θ := by
    dsimp only [j]
    rw [hp]
    exact pivot_mem _ _ _
  obtain ⟨kl, hkl, ks, hks, hlarge, hsmall, heleft, heright⟩ :=
    e.commonPivot_splits θ hj hj'
  have hid : (nativeWindow (n + 1) θ large e.bound).map (Function.Embedding.refl _) =
      nativeWindow (n + 1) θ large e.bound := Finset.map_refl
  let hl' : ((nativeWindow (n + 1) θ large e.bound).map (Function.Embedding.refl _)).Nonempty :=
    by simpa only [Finset.map_refl] using hl
  have hpl : pivot ((nativeWindow (n + 1) θ large e.bound).map (Function.Embedding.refl _)) hl' π =
      Function.Embedding.refl _ j := by
    simp only [Function.Embedding.refl_apply, j]
    apply (pivot_eq_iff _ _ _ _).2
    rw [hid]
    exact (pivot_eq_iff _ _ _ _).1 rfl
  have hfoldL := fold_eq_pivotLocal large e.bound θ π (Function.Embedding.refl _)
    (p large.level) hscore kl hkl j hlarge hl' hpl
  have hne : j ≠ r := ((mem_erasedWindow e θ j).1 hj').1
  obtain ⟨i, hie⟩ := Fin.exists_succAbove_eq hne
  have hi : i.val = small.firstRank + ks := by
    rw [← hie, eraseBoundary_succAbove] at hsmall
    exact hsmall
  have hps (i : Fin n) : retainedPriority r p small.level i.val =
      (π (r.succAboveOrderEmb.toEmbedding i)).val := by
    change retainedPriority r p small.level i.val = (π (r.succAbove i)).val
    simpa [retainedPriority, i.isLt, e.level] using hscore (r.succAbove i)
  have hfoldS := fold_eq_pivotLocal small e.smallBound θ π r.succAboveOrderEmb.toEmbedding
    (retainedPriority r p small.level) hps ks hks i hi hs (hp.symm.trans hie.symm)
  exact ⟨kl, hkl, ks, hks, hlarge, hsmall, heleft, heright,
    build_split_of_fold _ _ _ _ _ hsize hfoldL, build_split_of_fold _ _ _ _ _ hsize' hfoldS⟩

private theorem tail_snoc (i : ℕ) (p : Fin (i + 1) → Bool) (b : Bool) :
    (fun j : Fin (i + 1) => Fin.snoc (α := fun _ : Fin (i + 2) => Bool) p b j.succ) =
      Fin.snoc (α := fun _ : Fin (i + 1) => Bool) (fun j : Fin i => p j.succ) b := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [Fin.succ_last, Fin.snoc_last]
  | cast j => simp only [Fin.succ_castSucc, Fin.snoc_castSucc]

/-- Extending a geometric path takes one step from the subtree already reached. -/
theorem geometricSubtree_snoc (t : ZenoTree) (i : ℕ) (p : Fin i → Bool) (b : Bool) :
    geometricSubtree t (i + 1) (Fin.snoc p b) =
      (geometricSubtree t i p).bind fun (k, u) =>
        (geometricSubtree u 1 (fun _ => b)).map (fun (j, v) => (k + j, v)) := by
  induction i generalizing t with
  | zero =>
    simp only [Fin.snoc_zero, geometricSubtree, Option.bind_some]
    cases t <;> cases b <;> simp
  | succ i ih =>
    cases t with
    | leaf s => simp only [geometricSubtree, Option.bind_none]
    | branch s k l r =>
      have h0 : Fin.snoc (α := fun _ : Fin (i + 2) => Bool) p b 0 = p 0 :=
        Fin.snoc_apply_zero (α := fun _ => Bool) b p
      have unfoldBranch (j : ℕ) (f : Fin (j + 1) → Bool) :
          geometricSubtree (.branch s k l r) (j + 1) f =
            if f 0 then (geometricSubtree r j (fun a => f a.succ)).map (fun (d, u) => (k + d, u))
            else geometricSubtree l j (fun a => f a.succ) := rfl
      rw [unfoldBranch (i + 1), unfoldBranch i, h0, tail_snoc]
      cases h : p 0
      · simpa only [h, Bool.false_eq_true, if_false] using ih l (fun j => p j.succ)
      · simp only [if_true, ih r (fun j => p j.succ)]
        cases he : geometricSubtree r i (fun j => p j.succ) with
        | none => simp
        | some a =>
          obtain ⟨j, v⟩ := a
          cases hv : geometricSubtree v 1 (fun _ => b) with
          | none => simp [hv]
          | some a =>
            obtain ⟨d, w⟩ := a
            simp [hv, Nat.add_assoc]

end Counterexample
end OnlineListLabeling

/- Counterexamples/PairedWindows.lean -/
namespace OnlineListLabeling.Counterexample

noncomputable def radius (N : ℕ) (θ : ℝ) (s : Subproblem) : ℝ :=
  ((N : ℝ) / 2 ^ s.level) * s.slack N θ / Real.sqrt (logCost N)

theorem mem_candidates {N : ℕ} {θ : ℝ} {s : Subproblem} {j : ℕ} :
    j ∈ s.candidates N θ ↔ j < s.count ∧
      (s.count : ℝ) / 2 - radius N θ s ≤ (j : ℝ) + 1 ∧
      (j : ℝ) + 1 ≤ (s.count : ℝ) / 2 + radius N θ s := by
  simp [Subproblem.candidates, radius]

/-- The two real-radius estimates give a uniform bound on the number of different
candidate identities, including at ancestors of the actual deletion. -/
theorem pairedWindowDisagreement_card {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (θ : ℝ)
    (hR : |radius (n + 1) θ large - radius n θ small| ≤ 1 / 2) :
    let s := nativeWindow (n + 1) θ large e.bound
    let t := erasedWindow e θ
    ((s ∪ t) \ (s ∩ t)).card ≤ 11 := by
  let s := nativeWindow (n + 1) θ large e.bound
  let t := erasedWindow e θ
  let base := Finset.Ico large.firstRank (large.firstRank + large.count)
  let S := s.map Fin.valEmbedding
  let T := t.map Fin.valEmbedding
  let f : ℕ → ℝ := fun j => (eraseBoundary r.val j : ℝ) + (large.firstRank : ℝ) - small.firstRank
  let c : ℝ := (large.firstRank : ℝ) + (large.count : ℝ) / 2 - 1
  let c' : ℝ := (large.firstRank : ℝ) + (small.count : ℝ) / 2 - 1
  let R := radius (n + 1) θ large
  let R' := radius n θ small
  have hc : |c - c'| ≤ 1 / 2 := by
    have hd := abs_le.mp e.counts_close
    apply abs_le.mpr
    dsimp [c, c']
    constructor <;> linarith
  have hleft : |(c - R) - (c' - R')| ≤ 1 := by
    have h := abs_le.mp hc
    have h' := abs_le.mp hR
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hright : |(c + R) - (c' + R')| ≤ 1 := by
    have h := abs_le.mp hc
    have h' := abs_le.mp hR
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS (j : ℕ) : j ∈ S ↔ j ∈ base ∧ c - R ≤ (j : ℝ) ∧ (j : ℝ) ≤ c + R := by
    constructor
    · intro hj
      obtain ⟨k, hk, he⟩ := Finset.mem_map.mp hj
      change k.val = j at he
      obtain ⟨a, ha, hi⟩ := (mem_nativeWindow k).1 hk
      rw [mem_candidates] at ha
      have hval : j = large.firstRank + a := he.symm.trans hi
      have hval' : (j : ℝ) = (large.firstRank : ℝ) + (a : ℝ) := by exact_mod_cast hval
      refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · dsimp [c, R]; linarith [ha.2.1]
      · dsimp [c, R]; linarith [ha.2.2]
    · rintro ⟨hj, hl, hu⟩
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
      let a := j - large.firstRank
      let k : Fin (n + 1) := ⟨j, hhi.trans_le e.bound⟩
      have hval : j = large.firstRank + a := by dsimp [a]; omega
      have hval' : (j : ℝ) = (large.firstRank : ℝ) + (a : ℝ) := by exact_mod_cast hval
      refine Finset.mem_map.mpr ⟨k, (mem_nativeWindow k).2 ⟨a, mem_candidates.mpr ⟨?_, ?_, ?_⟩, hval⟩, rfl⟩
      · omega
      · dsimp [c, R] at hl; linarith
      · dsimp [c, R] at hu; linarith
  have hTsub : T ⊆ base := by
    intro j hj
    obtain ⟨k, hk, hval⟩ := Finset.mem_map.mp hj
    change k.val = j at hval
    obtain ⟨hne, a, ha, he⟩ := (mem_erasedWindow e θ k).1 hk
    have hkne : k.val ≠ r.val := fun hh => hne (Fin.ext hh)
    have ha' := (mem_candidates.mp ha).1
    rw [← hval]
    apply Finset.mem_Ico.mpr
    apply (eraseBoundary_mem_Ico hkne).2
    rw [← e.start, ← e.finish, he]
    omega
  have hT (j : ℕ) (hj : j ∈ base) (hne : j ∉ ({r.val} : Finset ℕ)) :
      j ∈ T ↔ c' - R' ≤ f j ∧ f j ≤ c' + R' := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    have hjne : j ≠ r.val := by simpa using hne
    constructor
    · intro ht
      obtain ⟨k, hk, hval⟩ := Finset.mem_map.mp ht
      change k.val = j at hval
      obtain ⟨_, a, ha, he⟩ := (mem_erasedWindow e θ k).1 hk
      rw [hval] at he
      have he' : (eraseBoundary r.val j : ℝ) = (small.firstRank : ℝ) + (a : ℝ) := by exact_mod_cast he
      rw [mem_candidates] at ha
      dsimp [c', R', f]
      constructor <;> linarith [ha.2.1, ha.2.2]
    · rintro ⟨hl, hu⟩
      let k : Fin (n + 1) := ⟨j, hhi.trans_le e.bound⟩
      have hkb : k ≠ r := fun h => hjne (congrArg Fin.val h)
      have hb := (eraseBoundary_mem_Ico hjne).1 ⟨hlo, hhi⟩
      rw [← e.start, ← e.finish] at hb
      let a := eraseBoundary r.val j - small.firstRank
      have he : eraseBoundary r.val j = small.firstRank + a := by dsimp [a]; omega
      have he' : (eraseBoundary r.val j : ℝ) = (small.firstRank : ℝ) + (a : ℝ) := by exact_mod_cast he
      refine Finset.mem_map.mpr ⟨k, (mem_erasedWindow e θ k).2 ⟨hkb, a, mem_candidates.mpr ⟨?_, ?_, ?_⟩, he⟩, rfl⟩
      · omega
      · dsimp [c', R', f] at hl; linarith
      · dsimp [c', R', f] at hu; linarith
  have hf (j : ℕ) (_ : j ∈ base) (_ : j ∉ ({r.val} : Finset ℕ)) : |f j - (j : ℝ)| ≤ 1 := by
    dsimp only [f]
    rw [e.start]
    unfold eraseBoundary
    split_ifs with hj hstart
    · rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 1 ≤ large.firstRank), Nat.cast_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [Nat.cast_sub (by omega : 1 ≤ large.firstRank), Nat.cast_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcard := windowDisagreement_card base S T {r.val} f (c - R) (c + R) (c' - R') (c' + R')
    (by simp) hleft hright hS hTsub hT hf
  change ((s ∪ t) \ (s ∩ t)).card ≤ 11
  have hmap : (((s ∪ t) \ (s ∩ t)).map Fin.valEmbedding).card = ((s ∪ t) \ (s ∩ t)).card :=
    Finset.card_map _
  rw [← hmap, Finset.map_sdiff, Finset.map_union, Finset.map_inter]
  exact hcard

/-- A common candidate window of size `u` loses at most `11/u` in one coupled step. -/
theorem meanPairedPivotDisagreement_le {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (θ : ℝ)
    (hR : |radius (n + 1) θ large - radius n θ small| ≤ 1 / 2)
    (hl : (nativeWindow (n + 1) θ large e.bound).Nonempty) (hs : (erasedWindow e θ).Nonempty) :
    mean (fun π : Equiv.Perm (Fin (n + 1)) =>
      if pivot (nativeWindow (n + 1) θ large e.bound) hl π ≠ pivot (erasedWindow e θ) hs π
      then (1 : ℝ) else 0) ≤ 11 / ((nativeWindow (n + 1) θ large e.bound ∪ erasedWindow e θ).card : ℝ) := by
  apply (meanPivotDisagreement_le _ _ hl hs).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast pairedWindowDisagreement_card e θ hR

/-- Counting the integer ranks in a real interval introduces at most one unit of error
on either side of its length. -/
theorem integerWindow_card (N : ℕ) (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u < N) :
    let count := ((Finset.range N).filter (fun j : ℕ => l ≤ (j : ℝ) ∧ (j : ℝ) ≤ u)).card
    u - l - 1 ≤ (count : ℝ) ∧ (count : ℝ) ≤ u - l + 1 := by
  classical
  have hu0 : 0 ≤ u := hl.trans hlu
  have hfloor : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
  have hceil : l ≤ (⌈l⌉₊ : ℝ) := Nat.le_ceil l
  have hf : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hc : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one hl
  have hset : (Finset.range N).filter (fun j : ℕ => l ≤ (j : ℝ) ∧ (j : ℝ) ≤ u) =
      Finset.Icc ⌈l⌉₊ ⌊u⌋₊ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hu0]
    constructor
    · exact And.right
    · intro hj
      exact ⟨by exact_mod_cast hj.2.trans_lt hu, hj⟩
  rw [hset, Nat.card_Icc]
  dsimp only
  by_cases hsub : ⌈l⌉₊ ≤ ⌊u⌋₊ + 1
  · rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith, by linarith⟩
  · have hlt : (⌊u⌋₊ : ℝ) + 1 < (⌈l⌉₊ : ℝ) := by exact_mod_cast lt_of_not_ge hsub
    rw [Nat.sub_eq_zero_of_le (lt_of_not_ge hsub).le, Nat.cast_zero]
    exact ⟨by linarith, by linarith⟩

end OnlineListLabeling.Counterexample

/- Solutions/FixedAmbientWindows.lean -/
namespace OnlineListLabeling

open Counterexample

/-- The smaller deletion window expressed in the original local rank coordinates. -/
noncomputable def frozenSurvivorWindow (K : ℕ) (η : ℝ) (s : Subproblem) (r : Fin s.count) : Finset ℕ :=
  (Finset.range s.count).filter fun j =>
    j ≠ r.val ∧ eraseBoundary r.val j ∈ ({s with count := s.count - 1}.candidates K η)

private theorem frozen_radius_formula (K : ℕ) (η : ℝ) (s : Subproblem) (hK : 0 < K) :
    radius K η s =
      (((K : ℝ) / 2 ^ s.level) * (η / 2) - |(s.count : ℝ) - (K : ℝ) / 2 ^ s.level|) /
        Real.sqrt (logCost K) := by
  let D := (K : ℝ) / 2 ^ s.level
  have hD : 0 < D := by dsimp [D]; positivity
  have he : D * |(s.count : ℝ) / D - 1| = |(s.count : ℝ) - D| := by
    rw [← abs_of_pos hD, ← abs_mul, abs_of_pos hD]
    congr 1
    field_simp
  change D * (η / 2 - |(s.count : ℝ) / D - 1|) / _ = _
  rw [mul_sub, he]

private theorem frozen_sqrt_lower (K : ℕ) (hK : 32 ≤ K) : 2 ≤ Real.sqrt (logCost K) := by
  have hlog : 4 ≤ logCost K := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show (0 : ℝ) < (2 : ℝ) ^ (4 : ℕ) by positivity)
      (show (2 : ℝ) ^ (4 : ℕ) ≤ (K : ℝ) by norm_num; exact_mod_cast (show 16 ≤ K by omega))
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  calc
    2 = Real.sqrt 4 := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt hlog

theorem frozen_radius_change (K : ℕ) (η : ℝ) (s : Subproblem) (r : Fin s.count) (hK : 32 ≤ K) :
    |radius K η s - radius K η {s with count := s.count - 1}| ≤ 1 / 2 := by
  let D := (K : ℝ) / 2 ^ s.level
  have hcnt : ((s.count - 1 : ℕ) : ℝ) = (s.count : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ s.count by have := r.isLt; omega), Nat.cast_one]
  rw [frozen_radius_formula _ _ _ (by omega), frozen_radius_formula _ _ _ (by omega)]
  change |(D * (η / 2) - |(s.count : ℝ) - D|) / _ -
      (D * (η / 2) - |((s.count - 1 : ℕ) : ℝ) - D|) / _| ≤ _
  rw [hcnt, ← sub_div, abs_div, show (D * (η / 2) - |(s.count : ℝ) - D|) -
      (D * (η / 2) - |(s.count : ℝ) - 1 - D|) =
        |(s.count : ℝ) - 1 - D| - |(s.count : ℝ) - D| by ring]
  have hsqrt := frozen_sqrt_lower K hK
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (show 0 < Real.sqrt (logCost K) by linarith)).2
  have h := abs_abs_sub_abs_le_abs_sub ((s.count : ℝ) - 1 - D) ((s.count : ℝ) - D)
  rw [show (s.count : ℝ) - 1 - D - ((s.count : ℝ) - D) = -1 by ring] at h
  norm_num at h
  linarith

theorem frozenWindowDisagreement_card (K : ℕ) (η : ℝ) (s : Subproblem)
    (r : Fin s.count) (hK : 32 ≤ K) :
    (((s.candidates K η).toFinset ∪ frozenSurvivorWindow K η s r) \
      ((s.candidates K η).toFinset ∩ frozenSurvivorWindow K η s r)).card ≤ 11 := by
  classical
  let t := {s with count := s.count - 1}
  let mid : ℝ := (s.count : ℝ) / 2 - 1
  let mid' : ℝ := (t.count : ℝ) / 2 - 1
  have hmid : mid - mid' = 1 / 2 := by
    dsimp [mid, mid', t]
    rw [Nat.cast_sub (show 1 ≤ s.count by have := r.isLt; omega), Nat.cast_one]
    ring
  have hR : |radius K η s - radius K η t| ≤ 1 / 2 := frozen_radius_change K η s r hK
  refine windowDisagreement_card (Finset.range s.count) _ _ {r.val}
    (fun j => (eraseBoundary r.val j : ℝ)) (mid - radius K η s) (mid + radius K η s)
    (mid' - radius K η t) (mid' + radius K η t) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp hR).2], by linarith [(abs_le.mp hR).1]⟩
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp hR).1], by linarith [(abs_le.mp hR).2]⟩
  · intro j
    simp only [List.mem_toFinset, mem_candidates, Finset.mem_range]
    dsimp only [mid]
    constructor <;> rintro ⟨hj, hl, hu⟩ <;> exact ⟨hj, by linarith, by linarith⟩
  · exact Finset.filter_subset _ _
  · intro j hj hjr
    have hne : j ≠ r.val := by simpa using hjr
    have hJ := Finset.mem_range.mp hj
    have hu : eraseBoundary r.val j < t.count := by
      change eraseBoundary r.val j < s.count - 1
      unfold eraseBoundary
      have := r.isLt
      split_ifs <;> omega
    simp only [frozenSurvivorWindow, Finset.mem_filter, hj, true_and, mem_candidates]
    dsimp only [mid', t] at hu ⊢
    have htrue : (j ≠ r.val) = True := propext (iff_true_intro hne)
    simp only [htrue, true_and, hu]
    constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩
  · intro j _ _
    unfold eraseBoundary
    split_ifs with hj
    · rw [Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one]
      norm_num
    · simp

end OnlineListLabeling

namespace OnlineListLabeling

open Counterexample

private theorem foldCompareCongr (f g : ℕ → ℕ) (P : ℕ → Prop)
    (hcmp : ∀ i j, P i → P j → (f i < f j ↔ g i < g j)) :
    ∀ (xs : List ℕ) (best : ℕ), P best → (∀ x ∈ xs, P x) →
      xs.foldl (fun a x => if f x < f a then x else a) best =
        xs.foldl (fun a x => if g x < g a then x else a) best := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
      intro best hbest hxs
      have hx := hxs x (by simp)
      have ht : ∀ y ∈ xs, P y := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      rw [List.foldl_cons, List.foldl_cons]
      have hc := hcmp x best hx hbest
      by_cases h : f x < f best
      · rw [if_pos h, if_pos (hc.mp h)]
        exact ih x hx ht
      · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]
        exact ih best hbest ht

/-- At fixed reference count, transporting the same rank priorities to another
rank origin leaves all slot assignments inside the block unchanged. -/
theorem frozenSlotsCongr (K : ℕ) (η : ℝ) (p p' : Priority) :
    ∀ (fuel : ℕ) (s t : Subproblem),
    s.level = t.level → s.count = t.count → s.firstSlot = t.firstSlot → s.width = t.width →
    (∀ l, s.level ≤ l → l < s.level + fuel → ∀ j < s.count,
      p l (s.firstRank + j) = p' l (t.firstRank + j)) →
    ∀ j, (buildZenoTree K η p fuel s).slot j = (buildZenoTree K η p' fuel t).slot j := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t _ hc hf hw _ j
    simp [buildZenoTree, ZenoTree.slot, hc, hf, hw]
  | succ fuel ih =>
    intro s t hl hc hf hw hscore j
    have hcs : s.candidates K η = t.candidates K η := by
      simp [Subproblem.candidates, Subproblem.slack, Subproblem.density, hl, hc]
    let cs := s.candidates K η
    let f := fun j => p s.level (s.firstRank + j)
    let g := fun j => p' t.level (t.firstRank + j)
    by_cases hs : cs.length ≤ 4
    · have ht : (t.candidates K η).length ≤ 4 := hcs ▸ hs
      have hss : (s.candidates K η).length ≤ 4 := hs
      simp only [buildZenoTree, if_pos hss, if_pos ht, ZenoTree.slot, hc, hf, hw]
    · have hsn : ¬ (s.candidates K η).length ≤ 4 := hs
      have hb (j : ℕ) (hj : j ∈ cs) : j < s.count := (Counterexample.mem_candidates.mp hj).1
      have hhead : cs.headD 0 ∈ cs := by
        cases h : cs with
        | nil => simp [h] at hs
        | cons x xs => simp
      have hfg (j) (hj : j ∈ cs) : f j = g j := by
        change p s.level (s.firstRank + j) = p' t.level (t.firstRank + j)
        rw [← hl]
        exact hscore _ le_rfl (by omega) _ (hb j hj)
      let k := cs.foldl (fun a x => if f x < f a then x else a) (cs.headD 0) + 1
      have hfold : cs.foldl (fun a x => if f x < f a then x else a) (cs.headD 0) =
          cs.foldl (fun a x => if g x < g a then x else a) (cs.headD 0) :=
        foldCompareCongr f g (· ∈ cs) (fun a b ha hb => by rw [hfg a ha, hfg b hb])
          cs _ hhead (fun _ h => h)
      rw [show buildZenoTree K η p (fuel + 1) s =
          .branch s k (buildZenoTree K η p fuel (Counterexample.leftSubproblem s k))
            (buildZenoTree K η p fuel (Counterexample.rightSubproblem s k)) by
              simp only [buildZenoTree, if_neg hs, k, f, cs, Counterexample.leftSubproblem, Counterexample.rightSubproblem],
          show buildZenoTree K η p' (fuel + 1) t =
          .branch t k (buildZenoTree K η p' fuel (Counterexample.leftSubproblem t k))
            (buildZenoTree K η p' fuel (Counterexample.rightSubproblem t k)) by
              simp only [buildZenoTree, ← hcs, if_neg hsn, k, f, g, cs, Counterexample.leftSubproblem,
                Counterexample.rightSubproblem, ← hfold]]
      have hfoldIn : ∀ (xs : List ℕ) (a : ℕ), a ∈ cs → (∀ x ∈ xs, x ∈ cs) →
          xs.foldl (fun a x => if f x < f a then x else a) a ∈ cs := by
        intro xs
        induction xs with
        | nil => simpa
        | cons x xs ih =>
          intro a ha hs
          rw [List.foldl_cons]
          apply ih _ _ (fun y hy => hs y (List.mem_cons_of_mem _ hy))
          split
          · exact hs x (by simp)
          · exact ha
      have hk : k ≤ s.count := hb _ (hfoldIn cs _ hhead (fun _ h => h))
      simp only [ZenoTree.slot]
      split
      · apply ih (Counterexample.leftSubproblem s k) (Counterexample.leftSubproblem t k)
          (by simp [Counterexample.leftSubproblem, hl]) rfl hf
          (by simp [Counterexample.leftSubproblem, hw])
        intro l hlo hhi u hu
        dsimp [Counterexample.leftSubproblem] at hlo hhi hu ⊢
        exact hscore l (by omega) (by omega) u (by omega)
      · apply ih _ _ (by simp [Counterexample.rightSubproblem, hl])
          (by simp [Counterexample.rightSubproblem, hc]) (by simp [Counterexample.rightSubproblem, hf, hw])
          (by simp [Counterexample.rightSubproblem, hw])
        intro l hlo hhi u hu
        dsimp [Counterexample.rightSubproblem] at hlo hhi hu ⊢
        simp only [Nat.add_assoc]
        exact hscore l (by omega) (by omega) (k + u) (by omega)

/-- Stop at a leaf or when the two branch pivots differ under shared priorities. -/
noncomputable def frozenStop {α : Type} [LinearOrder α] (s t : Finset α) (π : Equiv.Perm α) : ℝ :=
  if hs : 4 < s.card ∧ 4 < t.card then
    if Counterexample.pivot s (Finset.card_pos.mp (by omega : 0 < s.card)) π ≠
        Counterexample.pivot t (Finset.card_pos.mp (by omega : 0 < t.card)) π then 1 else 0
  else 1

theorem frozenStop_bound {α : Type} [LinearOrder α] [Fintype α] (s t : Finset α)
    (h : ((s ∪ t) \ (s ∩ t)).card ≤ 11) :
    mean (frozenStop s t) ≤ 16 / ((s.card : ℝ) + 1) := by
  change mean (fun π => frozenStop s t π) ≤ _
  have hpos : 0 < (s.card : ℝ) + 1 := by positivity
  by_cases hs : 4 < s.card ∧ 4 < t.card
  · let hs' := Finset.card_pos.mp (by omega : 0 < s.card)
    let ht' := Finset.card_pos.mp (by omega : 0 < t.card)
    have hcard : (s.card : ℝ) ≤ (s ∪ t).card := by
      exact_mod_cast Finset.card_le_card (Finset.subset_union_left : s ⊆ s ∪ t)
    have hc : 5 ≤ (s.card : ℝ) := by exact_mod_cast (show 5 ≤ s.card by omega)
    simp only [frozenStop, dif_pos hs]
    refine (Counterexample.meanPivotDisagreement_le s t hs' ht').trans ?_
    calc
      _ ≤ 11 / ((s ∪ t).card : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
      _ ≤ 11 / (s.card : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hcard
      _ ≤ _ := (div_le_div_iff₀ (by linarith) hpos).2 (by linarith)
  · have hcard : s.card ≤ 15 := by
      have hpart := Finset.card_sdiff_add_card_eq_card
        (Finset.inter_subset_union : s ∩ t ⊆ s ∪ t)
      have hl := Finset.card_le_card (Finset.subset_union_left : s ⊆ s ∪ t)
      have hr := Finset.card_le_card (Finset.inter_subset_right : s ∩ t ⊆ t)
      omega
    have hf : Nonempty (Equiv.Perm α) := ⟨Equiv.refl α⟩
    have h16 : (s.card : ℝ) + 1 ≤ 16 := by exact_mod_cast (show s.card+1 ≤ 16 by omega)
    simp only [frozenStop, dif_neg hs]
    unfold mean
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self (by positivity)]
    exact (le_div_iff₀ hpos).2 (by simpa using h16)

theorem frozenNodeChargeRatio (K : ℕ) (η : ℝ) (s : Subproblem)
    (hK : 32 ≤ K) (hη : η ≤ 1) (hmargin : 0 < s.slack K η) :
    (s.count : ℝ) / ((s.candidates K η).length + 1 : ℕ) ≤
      (3 / 2 : ℝ) * Real.sqrt (logCost K) / s.slack K η := by
  classical
  let D := (K : ℝ) / 2 ^ s.level
  let S := Real.sqrt (logCost K)
  let R := radius K η s
  let a : ℝ := s.count
  let c : ℝ := (s.candidates K η).length
  have hD : 0 < D := by dsimp [D]; positivity
  have hS : 2 ≤ S := frozen_sqrt_lower K hK
  have hR : R = D * s.slack K η / S := rfl
  have hRad : R = (D * (η / 2) - |a - D|) / S := frozen_radius_formula K η s (by omega)
  have hRmul : R * S = D * s.slack K η := (eq_div_iff (by linarith : S ≠ 0)).mp hR
  have hcoarse : D * (η / 2) - |a - D| ≤ a / 2 := by
    have hη' := mul_le_mul_of_nonneg_left hη hD.le
    by_cases h : D ≤ a
    · rw [abs_of_nonneg (by linarith : 0 ≤ a-D)]
      linarith
    · rw [abs_of_nonpos (by linarith : a-D ≤ 0)]
      linarith
  have hRnonneg : 0 ≤ R := by rw [hR]; exact div_nonneg (mul_nonneg hD.le hmargin.le) (by linarith)
  have hRsmall : R ≤ a / 4 := by
    have hmul := (eq_div_iff (by linarith : S ≠ 0)).mp hRad
    nlinarith [mul_nonneg hRnonneg (sub_nonneg.mpr hS)]
  have ha : a ≤ (3 / 2 : ℝ) * D := by
    have hpos : 0 < D * s.slack K η := mul_pos hD hmargin
    have hr := (eq_div_iff (by linarith : S ≠ 0)).mp hRad
    have hh := mul_le_mul_of_nonneg_left hη hD.le
    linarith [le_abs_self (a - D)]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcR : R ≤ c + 1 := by
    by_cases h : R ≤ 1
    · linarith
    · let lo := a / 2 - 1 - R
      let hi := a / 2 - 1 + R
      have hlo : 0 ≤ lo := by dsimp [lo]; linarith
      have hhi : hi < (s.count : ℝ) := by change hi < a; dsimp [hi]; linarith
      have hcard := (Counterexample.integerWindow_card s.count lo hi hlo
        (by dsimp [lo, hi]; linarith) hhi).1
      have he : (s.candidates K η).toFinset = (Finset.range s.count).filter
          (fun j : ℕ => lo ≤ (j : ℝ) ∧ (j : ℝ) ≤ hi) := by
        ext j
        simp only [List.mem_toFinset, Counterexample.mem_candidates, Finset.mem_filter, Finset.mem_range]
        dsimp [lo, hi, a, R]
        constructor <;> rintro ⟨hj, hl, hu⟩ <;> exact ⟨hj, by linarith, by linarith⟩
      have hnodup : (s.candidates K η).Nodup := (List.nodup_range).filter _
      rw [← he, List.toFinset_card_of_nodup hnodup] at hcard
      dsimp only [lo, hi] at hcard
      change _ ≤ c at hcard
      linarith
  change a / ((s.candidates K η).length + 1 : ℕ) ≤ (3/2 : ℝ) * S / s.slack K η
  push_cast
  change a / (c+1) ≤ _
  apply (div_le_div_iff₀ (by linarith) hmargin).2
  have ht := mul_le_mul_of_nonneg_right ha hmargin.le
  have hu := mul_le_mul_of_nonneg_left hcR (show 0 ≤ (3 / 2 : ℝ) * S by positivity)
  nlinarith only [ht, hu, hRmul]

/-- A subtree that does not contain the deletion keeps its entire placement
under the shared surviving priorities and reference count. -/
theorem frozenOffPathSlots {k : ℕ} (K fuel : ℕ) (η : ℝ) (p : Priority) {r : Fin (k+1)}
    {s t : Subproblem} (e : ErasedInterval r s t)
    (hoff : r.val < s.firstRank ∨ s.firstRank + s.count ≤ r.val) :
    ∀ j, (buildZenoTree K η p fuel s).slot j =
      (buildZenoTree K η (p.erase r) fuel t).slot j := by
  apply frozenSlotsCongr K η p (p.erase r) fuel s t e.level.symm (e.notContaining_count hoff).symm
    e.firstSlot.symm e.width.symm
  intro l _ _ j hj
  let a : Fin (k+1) := ⟨s.firstRank+j, by have := e.bound; omega⟩
  have hra : a ≠ r := by
    intro he
    have he' := congrArg Fin.val he
    change s.firstRank+j = r.val at he'
    omega
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hra
  have her : eraseBoundary r.val a.val = i.val := by rw [← hi, eraseBoundary_succAbove]
  have hix : t.firstRank + j = i.val := by
    rw [e.start, ← her]
    change eraseBoundary r.val s.firstRank + j = eraseBoundary r.val (s.firstRank+j)
    unfold eraseBoundary
    split_ifs <;> omega
  rw [hix]
  simp only [Priority.erase, dif_pos i.isLt]
  exact congrArg (fun z : Fin (k+1) => p l z.val) hi.symm

theorem frozenSurvivorWindow_card (K : ℕ) (η : ℝ) (s : Subproblem) (r : Fin s.count) :
    (frozenSurvivorWindow K η s r).card = ({s with count := s.count - 1}.candidates K η).length := by
  classical
  let t := {s with count := s.count - 1}
  let lift : ℕ ↪ ℕ :=
    ⟨fun j => if j < r.val then j else j + 1, by intro i j h; dsimp at h; split_ifs at h <;> omega⟩
  have hmap : frozenSurvivorWindow K η s r = (t.candidates K η).toFinset.map lift := by
    ext j
    simp only [frozenSurvivorWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_map, List.mem_toFinset]
    change j < s.count ∧ (j ≠ r.val ∧ eraseBoundary r.val j ∈ t.candidates K η) ↔
      ∃ i ∈ t.candidates K η, lift i = j
    constructor
    · rintro ⟨hj, hne, ht⟩
      refine ⟨eraseBoundary r.val j, ht, ?_⟩
      change (if eraseBoundary r.val j < r.val then _ else _) = j
      unfold eraseBoundary
      split_ifs <;> omega
    · rintro ⟨i, hi, rfl⟩
      have hk : i < s.count - 1 := (Counterexample.mem_candidates.mp hi).1
      have hr := r.isLt
      change (if i < r.val then i else i+1) < s.count ∧
        (if i < r.val then i else i+1) ≠ r.val ∧
          eraseBoundary r.val (if i < r.val then i else i+1) ∈ t.candidates K η
      unfold eraseBoundary
      split_ifs <;> first | omega | (refine ⟨by omega, by omega, ?_⟩; convert hi using 1 <;> omega)
  rw [hmap, Finset.card_map, List.toFinset_card_of_nodup]
  unfold Subproblem.candidates
  exact List.nodup_range.filter _

/-- Conditioning on all earlier priority levels leaves a fresh uniform permutation
at the current level. Later priority levels do not enter the expectation. -/
theorem meanPriorityLevel {α : Type} [Fintype α] [Nonempty α] {i L : ℕ}
    (hi : i < L) (f : (Fin i → α) → α → ℝ) :
    mean (fun t : Fin L → α => f (fun j => t (j.castLE (by omega))) (t ⟨i, hi⟩)) =
      mean (fun p => mean (f p)) := by
  let g := fun t : Fin (i+1) → α => f (fun j => t j.castSucc) (t (Fin.last i))
  change mean (fun t : Fin L → α => g (fun j => t (j.castLE (by omega)))) = _
  rw [mean_prefix (show i+1 ≤ L by omega) g, mean_snoc]
  simp [g]

private noncomputable def nominal (K i : ℕ) : ℝ := (K : ℝ) / 2 ^ i

private theorem nominal_succ (K i : ℕ) : nominal K (i+1) = nominal K i / 2 := by
  simp only [nominal, pow_succ, div_div]

theorem frozenChildrenSlack (K : ℕ) (η : ℝ) (s : Subproblem) (j : ℕ) (hK : 32 ≤ K)
    (hs : 0 < s.slack K η) (hj : j ∈ s.candidates K η) :
    0 < (leftSubproblem s (j+1)).slack K η ∧ 0 < (rightSubproblem s (j+1)).slack K η := by
  let D := nominal K s.level
  let S := Real.sqrt (logCost K)
  let u := s.density K
  let δ := (2 * ((j : ℝ) + 1 - (s.count : ℝ) / 2)) / D
  have hD : 0 < D := by dsimp [D, nominal]; positivity
  have hlog : 5 ≤ logCost K := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show (0 : ℝ) < (2 : ℝ) ^ (5 : ℕ) by positivity)
      (show (2 : ℝ) ^ (5 : ℕ) ≤ (K : ℝ) by norm_num; exact_mod_cast hK)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  have hS : 2 < S := by
    calc
      (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ < _ := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  obtain ⟨hjCount, hjL, hjU⟩ := Counterexample.mem_candidates.mp hj
  change (s.count : ℝ) / 2 - D * s.slack K η / S ≤ (j : ℝ) + 1 at hjL
  change (j : ℝ) + 1 ≤ (s.count : ℝ) / 2 + D * s.slack K η / S at hjU
  have hR : |(j : ℝ) + 1 - (s.count : ℝ) / 2| ≤ D * s.slack K η / S := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hδ : |δ| < s.slack K η := by
    have hsmall : |δ| ≤ (2 : ℝ) * s.slack K η / S := by
      dsimp only [δ]
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hD]
      apply (div_le_iff₀ hD).mpr
      have hmul := mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℝ) ≤ 2)
      exact hmul.trans_eq (by ring)
    exact hsmall.trans_lt ((div_lt_iff₀ (by linarith : 0 < S)).2
      (by simpa [mul_comm] using mul_lt_mul_of_pos_left hS hs))
  have hleft : (leftSubproblem s (j+1)).density K = u + δ := by
    change ((j+1 : ℕ) : ℝ) / nominal K (s.level+1) = u + δ
    rw [nominal_succ, Nat.cast_add, Nat.cast_one]
    change ((j : ℝ) + 1) / (D / 2) = (s.count : ℝ) / D + δ
    dsimp only [δ]
    field_simp
    ring
  have hright : (rightSubproblem s (j+1)).density K = u - δ := by
    change ((s.count-(j+1) : ℕ) : ℝ) / nominal K (s.level+1) = u - δ
    rw [nominal_succ, Nat.cast_sub (by omega : j+1 ≤ s.count), Nat.cast_add, Nat.cast_one]
    change ((s.count : ℝ) - ((j : ℝ) + 1)) / (D / 2) = (s.count : ℝ) / D - δ
    dsimp only [δ]
    field_simp
    ring
  change |δ| < η/2 - |u - 1| at hδ
  constructor
  · unfold Subproblem.slack margin
    rw [hleft, show u + δ - 1 = (u-1)+δ by ring]
    linarith [abs_add_le (u-1) δ]
  · unfold Subproblem.slack margin
    rw [hright, show u - δ - 1 = (u-1)+(-δ) by ring]
    have hh := abs_add_le (u-1) (-δ)
    rw [abs_neg] at hh
    linarith

theorem frozenPivot_mem (K : ℕ) (η : ℝ) (p : Priority) (s : Subproblem)
    (hs : ¬ (s.candidates K η).length ≤ 4) :
    (s.candidates K η).foldl (fun a b =>
      if p s.level (s.firstRank + b) < p s.level (s.firstRank + a) then b else a)
      ((s.candidates K η).headD 0) ∈ s.candidates K η := by
  let cs := s.candidates K η
  let f := fun j => p s.level (s.firstRank + j)
  have ih (xs : List ℕ) (hx : ∀ t ∈ xs, t ∈ cs) (a : ℕ) (ha : a ∈ cs) :
      xs.foldl (fun a b => if f b < f a then b else a) a ∈ cs := by
    induction xs generalizing a with
    | nil => exact ha
    | cons b bs ih =>
      rw [List.foldl_cons]
      apply ih (fun t ht => hx t (List.mem_cons_of_mem _ ht))
      split
      · exact hx b (by simp)
      · exact ha
  apply ih _ (fun _ h => h)
  change cs.headD 0 ∈ cs
  cases h : cs with
  | nil => simp [cs, h] at hs
  | cons b bs => simp

theorem frozenLevelNodes_slack (K : ℕ) (η : ℝ) (p : Priority) (hK : 32 ≤ K) :
    ∀ (fuel : ℕ) (s : Subproblem), 0 < s.slack K η →
      ∀ i t, t ∈ (buildZenoTree K η p fuel s).levelNodes i →
        0 < t.slack K η ∧ t.level = s.level + i := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hs i t ht
    cases i with
    | zero => simp [buildZenoTree, ZenoTree.levelNodes, ZenoTree.root] at ht; subst t; exact ⟨hs, by simp⟩
    | succ i => simp [buildZenoTree, ZenoTree.levelNodes] at ht
  | succ fuel ih =>
    intro s hs i t ht
    by_cases hn : (s.candidates K η).length ≤ 4
    · simp only [buildZenoTree, if_pos hn] at ht
      cases i with
      | zero => simp [ZenoTree.levelNodes, ZenoTree.root] at ht; subst t; exact ⟨hs, by simp⟩
      | succ i => simp [ZenoTree.levelNodes] at ht
    · simp only [buildZenoTree, if_neg hn] at ht
      cases i with
      | zero => simp [ZenoTree.levelNodes, ZenoTree.root] at ht; subst t; exact ⟨hs, by simp⟩
      | succ i =>
        let j := (s.candidates K η).foldl (fun a b =>
          if p s.level (s.firstRank+b) < p s.level (s.firstRank+a) then b else a)
          ((s.candidates K η).headD 0)
        have hp : j ∈ s.candidates K η := frozenPivot_mem K η p s hn
        have hchild := frozenChildrenSlack K η s j hK hs hp
        change t ∈ (buildZenoTree K η p fuel (leftSubproblem s (j+1))).levelNodes i ++
          (buildZenoTree K η p fuel (rightSubproblem s (j+1))).levelNodes i at ht
        rcases List.mem_append.mp ht with h | h
        · obtain ⟨h1,h2⟩ := ih _ hchild.1 _ _ h
          exact ⟨h1, by dsimp [leftSubproblem] at h2; omega⟩
        · obtain ⟨h1,h2⟩ := ih _ hchild.2 _ _ h
          exact ⟨h1, by dsimp [rightSubproblem] at h2; omega⟩

theorem frozenTreeLevelDepth (M K i : ℕ) (η : ℝ) (p : Priority)
    (hK : 32 ≤ K) (hη : 0 < η) (hη' : η ≤ 1)
    (s : Subproblem) (hs : s ∈ (zenoTree M K η p).levelNodes i) :
    i ≤ Nat.log2 K + 1 := by
  have hr : 0 < (⟨0, 0, K, 0, M⟩ : Subproblem).slack K η := by
    simp [Subproblem.slack, Subproblem.density, margin, show (K : ℝ) ≠ 0 by exact_mod_cast (by omega : K ≠ 0)]
    positivity
  obtain ⟨hslack, hl⟩ := frozenLevelNodes_slack K η p hK _ _ hr i s hs
  change s.level = 0 + i at hl
  simp only [Nat.zero_add] at hl
  have huv : |s.density K - 1| < η / 2 := by
    change 0 < η/2 - |s.density K - 1| at hslack
    linarith
  obtain ⟨hlo,hhi⟩ := abs_lt.mp huv
  have hpos : (0 : ℝ) < s.density K := by linarith
  have hc : 1 ≤ s.count := by
    by_contra! h
    have h0 : s.count = 0 := by omega
    simp [Subproblem.density, h0] at hpos
  have hcount : (s.count : ℝ) * (2 : ℝ) ^ i ≤ 2 * (K : ℝ) := by
    have hden : 0 < (K : ℝ) / 2 ^ i := by positivity
    have hh : s.density K ≤ 2 := by linarith
    unfold Subproblem.density at hh
    rw [hl] at hh
    have hh' := (div_le_iff₀ hden).mp hh
    rw [← mul_div_assoc] at hh'
    exact (le_div_iff₀ (by positivity)).mp hh'
  have hpow : (2 : ℝ)^i ≤ (s.count : ℝ) * (2 : ℝ)^i := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (s.count : ℝ) by exact_mod_cast hc) (show 0 ≤ (2 : ℝ)^i by positivity))
  have hp : (2 : ℕ)^i ≤ 2*K := by exact_mod_cast hpow.trans hcount
  simpa [Nat.log2_two_mul (show K ≠ 0 by omega)] using (Nat.le_log2 (show 2*K ≠ 0 by omega)).2 hp

/-- The mass of an edit in this interval times the uniform local charge bound. -/
theorem frozenWeightedNodeEnvelope
    (K : ℕ) (η : ℝ) (s : Subproblem)
    (hK : 32 ≤ K) (hη : η ≤ 1) (hslack : 0 < s.slack K η) :
    ((s.count : ℝ) / K) * ((s.count : ℝ) * (16 / ((s.candidates K η).length + 1))) ≤
      36 * Real.sqrt (logCost K) * ((s.slack K η)⁻¹ / (2 : ℝ)^s.level) := by
  have hratio := frozenNodeChargeRatio K η s hK hη hslack
  push_cast at hratio
  have hloc : (s.count : ℝ) * (16 / ((s.candidates K η).length + 1)) ≤
      24 * (Real.sqrt (logCost K) / s.slack K η) := by
    calc
      _ = 16 * ((s.count : ℝ) / ((s.candidates K η).length + 1)) := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 16)
        have he : (16 : ℝ) * (3 / 2 * Real.sqrt (logCost K) / s.slack K η) =
            24 * (Real.sqrt (logCost K) / s.slack K η) := by ring
        rw [← he]
        exact hh
  have hmass : (s.count : ℝ) / K ≤ (3/2 : ℝ) / (2 : ℝ)^s.level := by
    have huv : |s.density K - 1| < η / 2 := by
      change 0 < η/2 - |s.density K - 1| at hslack
      linarith
    have hv : s.density K ≤ 3/2 := by linarith [(abs_lt.mp huv).2]
    unfold Subproblem.density at hv
    have hD : (0 : ℝ) < (K : ℝ) / 2 ^ s.level := by positivity
    apply (div_le_iff₀ (show 0 < (K : ℝ) by positivity)).2
    have hh := (div_le_iff₀ hD).1 hv
    convert hh using 1 <;> ring
  calc
    _ ≤ ((s.count : ℝ) / K) * (24 * (Real.sqrt (logCost K) / s.slack K η)) :=
      mul_le_mul_of_nonneg_left hloc (by positivity)
    _ ≤ _ := by
      have hun := mul_le_mul_of_nonneg_right hmass
        (show 0 ≤ 24 * (Real.sqrt (logCost K) / s.slack K η) by positivity)
      have he : 36 * Real.sqrt (logCost K) * ((s.slack K η)⁻¹ / (2 : ℝ)^s.level) =
          (3 / 2 : ℝ) / (2 : ℝ)^s.level * (24 * (Real.sqrt (logCost K) / s.slack K η)) := by ring
      rw [he]
      exact hun

private theorem frozenSuccAbove_val {a : ℕ} (r : Fin (a + 1)) (i : Fin a) :
    (r.succAbove i).val = if i.val < r.val then i.val else i.val + 1 := by
  by_cases h : i.castSucc < r
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact (if_pos h).symm
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    exact (if_neg h).symm

/-- If the unaffected blocks keep their placements, all relabelings can be
counted inside the affected contiguous rank block. -/
theorem editCost_eq_restrictBlock {n a : ℕ} (offset : ℕ) (hfit : offset + a ≤ n)
    (r : Fin (n+1)) (r' : Fin (a+1)) (hr : r.val = offset + r'.val)
    (small : RawLayout n) (large : RawLayout (n+1))
    (hstay : ∀ i : Fin n, (i.val < offset ∨ offset + a ≤ i.val) →
      small i = large (r.succAbove i)) :
    editCost r small large =
      editCost r'
        (fun i => small ⟨offset + i.val, by have := i.isLt; omega⟩)
        (fun i => large ⟨offset + i.val, by have := i.isLt; omega⟩) := by
  classical
  let f : Fin a ↪ Fin n :=
    ⟨fun i => ⟨offset + i.val, by have := i.isLt; omega⟩,
      fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let g : Fin (a+1) → Fin (n+1) := fun i => ⟨offset + i.val, by have := i.isLt; omega⟩
  have hsurvive (i : Fin a) : r.succAbove (f i) = g (r'.succAbove i) := by
    apply Fin.ext
    change (r.succAbove (f i)).val = offset + (r'.succAbove i).val
    rw [frozenSuccAbove_val, frozenSuccAbove_val, hr]
    change (if offset + i.val < offset + r'.val then offset+i.val else offset+i.val+1) =
      offset + if i.val < r'.val then i.val else i.val+1
    split_ifs <;> omega
  have hrel : (Finset.univ.filter (fun i : Fin n => small i ≠ large (r.succAbove i))) =
      (Finset.univ.filter (fun i : Fin a => small (f i) ≠ large (g (r'.succAbove i)))).map f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      have hinside : offset ≤ i.val ∧ i.val < offset+a := by
        by_contra h
        exact hi (hstay i (by omega))
      let j : Fin a := ⟨i.val - offset, by omega⟩
      have hj : f j = i := Fin.ext (by change offset + (i.val-offset) = i.val; omega)
      exact ⟨j, by simpa only [← hsurvive, hj] using hi, hj⟩
    · rintro ⟨j, hj, rfl⟩
      simpa only [hsurvive] using hj
  unfold editCost
  rw [hrel, Finset.card_map]
  rfl

end OnlineListLabeling

/- Solutions/FixedAmbientCharging.lean -/
namespace OnlineListLabeling

open Counterexample

private theorem candidate_lt_count {s : Subproblem} {K j : ℕ} {θ : ℝ}
    (hj : j ∈ s.candidates K θ) : j < s.count := by
  unfold Subproblem.candidates at hj
  exact List.mem_range.mp (List.mem_filter.mp hj).1

private theorem candidate_nodup (s : Subproblem) (K : ℕ) (θ : ℝ) :
    (s.candidates K θ).Nodup := by
  unfold Subproblem.candidates
  exact List.nodup_range.filter _

/-- Native candidate ranks with the subproblem's starting offset included. -/
noncomputable def frozenNativeWindow (K N : ℕ) (θ : ℝ) (s : Subproblem)
    (bound : s.firstRank + s.count ≤ N) : Finset (Fin N) :=
  (s.candidates K θ).toFinset.attach.map
    ⟨fun j => ⟨s.firstRank + j.val, by
        have hj := candidate_lt_count (List.mem_toFinset.mp j.property)
        omega⟩,
      fun x y he => Subtype.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩

theorem frozenNativeWindow_card (K N : ℕ) (θ : ℝ) (s : Subproblem) (h : s.firstRank + s.count ≤ N) :
    (frozenNativeWindow K N θ s h).card = (s.candidates K θ).length := by
  simp only [frozenNativeWindow, Finset.card_map, Finset.card_attach,
    List.toFinset_card_of_nodup (candidate_nodup s K θ)]

theorem mem_frozenNativeWindow {K N : ℕ} {θ : ℝ} {s : Subproblem} {h : s.firstRank + s.count ≤ N}
    (j : Fin N) :
    j ∈ frozenNativeWindow K N θ s h ↔
      ∃ k ∈ s.candidates K θ, j.val = s.firstRank + k := by
  constructor
  · intro hj
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hj
    exact ⟨k.val, List.mem_toFinset.mp k.property, (congrArg Fin.val hk).symm⟩
  · rintro ⟨k, hk, he⟩
    exact Finset.mem_map.mpr ⟨⟨k, List.mem_toFinset.mpr hk⟩, Finset.mem_attach _ _,
      Fin.ext he.symm⟩

/-- The smaller window represented in the larger set of rank identities. -/
noncomputable def frozenErasedWindow {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (K : ℕ) (θ : ℝ) : Finset (Fin (n + 1)) :=
  (frozenNativeWindow K n θ small e.smallBound).map r.succAboveOrderEmb.toEmbedding

theorem frozenErasedWindow_card {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (K : ℕ) (θ : ℝ) :
    (frozenErasedWindow e K θ).card = (small.candidates K θ).length := by
  rw [frozenErasedWindow, Finset.card_map, frozenNativeWindow_card]

theorem mem_frozenErasedWindow {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (K : ℕ) (θ : ℝ) (j : Fin (n + 1)) :
    j ∈ frozenErasedWindow e K θ ↔ j ≠ r ∧ ∃ k ∈ small.candidates K θ,
      eraseBoundary r.val j.val = small.firstRank + k := by
  constructor
  · intro hj
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hj
    change r.succAbove i = j at he
    subst j
    refine ⟨Fin.succAbove_ne _ _, ?_⟩
    rw [eraseBoundary_succAbove]
    exact (mem_frozenNativeWindow i).1 hi
  · rintro ⟨hne, hk⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [eraseBoundary_succAbove] at hk
    exact Finset.mem_map.mpr ⟨i, (mem_frozenNativeWindow i).2 hk, rfl⟩

theorem ErasedInterval.frozenCommonPivot_splits {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (K : ℕ) (θ : ℝ) {j : Fin (n + 1)}
    (hj : j ∈ frozenNativeWindow K (n + 1) θ large e.bound) (hj' : j ∈ frozenErasedWindow e K θ) :
    ∃ kl ∈ large.candidates K θ, ∃ ks ∈ small.candidates K θ,
      j.val = large.firstRank + kl ∧ eraseBoundary r.val j.val = small.firstRank + ks ∧
      ErasedInterval r (leftSubproblem large (kl + 1)) (leftSubproblem small (ks + 1)) ∧
      ErasedInterval r (rightSubproblem large (kl + 1)) (rightSubproblem small (ks + 1)) := by
  obtain ⟨kl, hkl, hl⟩ := (mem_frozenNativeWindow j).1 hj
  obtain ⟨hne, ks, hks, hs⟩ := (mem_frozenErasedWindow e K θ j).1 hj'
  refine ⟨kl, hkl, ks, hks, hl, hs, e.split (candidate_lt_count hkl) (candidate_lt_count hks) ?_⟩
  have hne' : j.val ≠ r.val := fun hv => hne (Fin.ext hv)
  rw [← Nat.add_assoc, ← Nat.add_assoc, ← hl, ← hs]
  unfold eraseBoundary
  split_ifs <;> omega

private theorem fold_eq_pivotLocal {K N M : ℕ} (s : Subproblem)
    (hb : s.firstRank + s.count ≤ N) (θ : ℝ) (π : Equiv.Perm (Fin M))
    (L : Fin N ↪ Fin M) (score : ℕ → ℕ)
    (hscore : ∀ i : Fin N, score i.val = (π (L i)).val)
    (x : ℕ) (hx : x ∈ s.candidates K θ) (i : Fin N) (hi : i.val = s.firstRank + x)
    (hs : ((frozenNativeWindow K N θ s hb).map L).Nonempty)
    (hp : pivot ((frozenNativeWindow K N θ s hb).map L) hs π = L i) :
    (s.candidates K θ).foldl
      (fun a b => if score (s.firstRank + b) < score (s.firstRank + a) then b else a)
      ((s.candidates K θ).headD 0) = x := by
  apply pivotFoldOfUniqueMinimum _ _ _ hx
  intro b hb' hbx
  let j : Fin N := ⟨s.firstRank + b, by have := candidate_lt_count hb'; omega⟩
  have hj : j ∈ frozenNativeWindow K N θ s hb := (mem_frozenNativeWindow j).2 ⟨b, hb', rfl⟩
  have hL : L j ∈ (frozenNativeWindow K N θ s hb).map L := Finset.mem_map_of_mem L hj
  have hle := pivot_le _ hs π hL
  rw [hp] at hle
  have hneq : i ≠ j := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = s.firstRank + b at hv
    omega
  have hlt : π (L i) < π (L j) := lt_of_le_of_ne hle (π.injective.ne (L.injective.ne hneq))
  have hv : (π (L i)).val < (π (L j)).val := hlt
  rw [← hscore i, ← hscore j, hi] at hv
  exact hv

private theorem build_split_of_fold (K : ℕ) (θ : ℝ) (p : Priority) (fuel : ℕ) (s : Subproblem)
    (hsize : 4 < (s.candidates K θ).length) {k : ℕ}
    (hfold : (s.candidates K θ).foldl
      (fun a b => if p s.level (s.firstRank + b) < p s.level (s.firstRank + a) then b else a)
      ((s.candidates K θ).headD 0) = k) :
    buildZenoTree K θ p (fuel + 1) s =
      .branch s (k + 1) (buildZenoTree K θ p fuel (leftSubproblem s (k + 1)))
        (buildZenoTree K θ p fuel (rightSubproblem s (k + 1))) := by
  simp only [buildZenoTree, if_neg (not_le_of_gt hsize), hfold, leftSubproblem, rightSubproblem]

/-- When the minimum priority has the same surviving identity, both actual builders split there. -/
theorem frozenCommonPivot_build_splits {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (K : ℕ) (θ : ℝ) (p : Priority) (π : Equiv.Perm (Fin (n + 1)))
    (hscore : ∀ j : Fin (n + 1), p large.level j.val = (π j).val)
    (hsize : 4 < (large.candidates K θ).length)
    (hsize' : 4 < (small.candidates K θ).length)
    (hl : (frozenNativeWindow K (n + 1) θ large e.bound).Nonempty) (hs : (frozenErasedWindow e K θ).Nonempty)
    (hp : pivot (frozenNativeWindow K (n + 1) θ large e.bound) hl π = pivot (frozenErasedWindow e K θ) hs π)
    (fuel : ℕ) :
    ∃ kl ∈ large.candidates K θ, ∃ ks ∈ small.candidates K θ,
      (pivot (frozenNativeWindow K (n + 1) θ large e.bound) hl π).val = large.firstRank + kl ∧
      eraseBoundary r.val (pivot (frozenNativeWindow K (n + 1) θ large e.bound) hl π).val = small.firstRank + ks ∧
      ErasedInterval r (leftSubproblem large (kl + 1)) (leftSubproblem small (ks + 1)) ∧
      ErasedInterval r (rightSubproblem large (kl + 1)) (rightSubproblem small (ks + 1)) ∧
      buildZenoTree K θ p (fuel + 1) large =
        .branch large (kl + 1) (buildZenoTree K θ p fuel (leftSubproblem large (kl + 1)))
          (buildZenoTree K θ p fuel (rightSubproblem large (kl + 1))) ∧
      buildZenoTree K θ (p.erase r) (fuel + 1) small =
        .branch small (ks + 1) (buildZenoTree K θ (p.erase r) fuel (leftSubproblem small (ks + 1)))
          (buildZenoTree K θ (p.erase r) fuel (rightSubproblem small (ks + 1))) := by
  let j := pivot (frozenNativeWindow K (n + 1) θ large e.bound) hl π
  have hj : j ∈ frozenNativeWindow K (n + 1) θ large e.bound := pivot_mem _ _ _
  have hj' : j ∈ frozenErasedWindow e K θ := by
    dsimp only [j]
    rw [hp]
    exact pivot_mem _ _ _
  obtain ⟨kl, hkl, ks, hks, hlarge, hsmall, heleft, heright⟩ :=
    ErasedInterval.frozenCommonPivot_splits e K θ hj hj'
  have hid : (frozenNativeWindow K (n + 1) θ large e.bound).map (Function.Embedding.refl _) =
      frozenNativeWindow K (n + 1) θ large e.bound := Finset.map_refl
  let hl' : ((frozenNativeWindow K (n + 1) θ large e.bound).map (Function.Embedding.refl _)).Nonempty :=
    by simpa only [Finset.map_refl] using hl
  have hpl : pivot ((frozenNativeWindow K (n + 1) θ large e.bound).map (Function.Embedding.refl _)) hl' π =
      Function.Embedding.refl _ j := by
    simp only [Function.Embedding.refl_apply, j]
    apply (pivot_eq_iff _ _ _ _).2
    rw [hid]
    exact (pivot_eq_iff _ _ _ _).1 rfl
  have hfoldL := fold_eq_pivotLocal large e.bound θ π (Function.Embedding.refl _)
    (p large.level) hscore kl hkl j hlarge hl' hpl
  have hne : j ≠ r := ((mem_frozenErasedWindow e K θ j).1 hj').1
  obtain ⟨i, hie⟩ := Fin.exists_succAbove_eq hne
  have hi : i.val = small.firstRank + ks := by
    rw [← hie, eraseBoundary_succAbove] at hsmall
    exact hsmall
  have hps (i : Fin n) : p.erase r small.level i.val =
      (π (r.succAboveOrderEmb.toEmbedding i)).val := by
    change p.erase r small.level i.val = (π (r.succAbove i)).val
    simpa [Priority.erase, i.isLt, e.level] using hscore (r.succAbove i)
  have hfoldS := fold_eq_pivotLocal small e.smallBound θ π r.succAboveOrderEmb.toEmbedding
    (p.erase r small.level) hps ks hks i hi hs (hp.symm.trans hie.symm)
  exact ⟨kl, hkl, ks, hks, hlarge, hsmall, heleft, heright,
    build_split_of_fold _ _ _ _ _ hsize hfoldL, build_split_of_fold _ _ _ _ _ hsize' hfoldS⟩


/-- Delete one global rank from the rank interval, preserving its slot interval. -/
def erasedSubproblem {n : ℕ} (r : Fin (n + 1)) (s : Subproblem) : Subproblem :=
  {s with
    firstRank := eraseBoundary r.val s.firstRank
    count := eraseBoundary r.val (s.firstRank + s.count) - eraseBoundary r.val s.firstRank}

theorem ErasedInterval.canonical {n : ℕ} (r : Fin (n + 1)) (s : Subproblem)
    (hb : s.firstRank + s.count ≤ n + 1) : ErasedInterval r s (erasedSubproblem r s) := by
  have hm := (eraseBoundary_mono r.val) (show s.firstRank ≤ s.firstRank + s.count by omega)
  exact ⟨rfl, by dsimp [erasedSubproblem]; omega, hb, rfl, rfl, rfl⟩

theorem ErasedInterval.eq_erasedSubproblem {n : ℕ} {r : Fin (n + 1)} {s t : Subproblem}
    (e : ErasedInterval r s t) : t = erasedSubproblem r s := by
  have hs := e.start
  have hf := e.finish
  have hl := e.level
  have hw := e.width
  have ha := e.firstSlot
  cases t
  simp only [erasedSubproblem, Subproblem.mk.injEq] at *
  exact ⟨hl, hs, by omega, ha, hw⟩

theorem ErasedInterval.inside_eq {n : ℕ} {r : Fin (n + 1)} {s t : Subproblem}
    (e : ErasedInterval r s t) (hr : s.firstRank ≤ r.val ∧ r.val < s.firstRank + s.count) :
    t = {s with count := s.count - 1} := by
  rw [ErasedInterval.eq_erasedSubproblem e]
  dsimp [erasedSubproblem, eraseBoundary]
  rw [if_neg (by omega), if_pos hr.2]
  congr 1
  omega

theorem frozenErasedWindow_sdiff_card {n : ℕ} {r : Fin (n + 1)} {s t : Subproblem}
    (e : ErasedInterval r s t) (K : ℕ) (η : ℝ) (hK : 32 ≤ K)
    (hr : s.firstRank ≤ r.val ∧ r.val < s.firstRank + s.count) :
    let l := frozenNativeWindow K (n + 1) η s e.bound
    let u := frozenErasedWindow e K η
    ((l ∪ u) \ (l ∩ u)).card ≤ 11 := by
  let r' : Fin s.count := ⟨r.val - s.firstRank, by omega⟩
  let f : {x : ℕ // x < s.count} ↪ Fin (n + 1) :=
    ⟨fun j => ⟨s.firstRank + j.val, by have := e.bound; have := j.property; omega⟩,
      fun _ _ he => Subtype.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  let a := (s.candidates K η).toFinset
  let b := frozenSurvivorWindow K η s r'
  let lift : Finset ℕ → Finset (Fin (n + 1)) := fun c =>
    ((Finset.univ : Finset (Fin s.count)).filter (fun i => i.val ∈ c)).map
      ⟨fun i => f ⟨i.val, i.isLt⟩, fun i j h => Fin.ext (congrArg Subtype.val (f.injective h))⟩
  have mem_lift (c : Finset ℕ) (j : Fin (n + 1)) :
      j ∈ lift c ↔ ∃ i ∈ c, i < s.count ∧ j.val = s.firstRank + i := by
    unfold lift
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨i.val, hi, i.isLt, (congrArg Fin.val he).symm⟩
    · rintro ⟨i, hi, hil, he⟩
      exact ⟨⟨i, hil⟩, hi, Fin.ext he.symm⟩
  have ha : lift a = frozenNativeWindow K (n+1) η s e.bound := by
    ext j
    rw [mem_lift, mem_frozenNativeWindow]
    simp only [a, List.mem_toFinset]
    exact ⟨fun ⟨i, hi, _, he⟩ => ⟨i, hi, he⟩,
      fun ⟨i, hi, he⟩ => ⟨i, hi, candidate_lt_count hi, he⟩⟩
  have inside := ErasedInterval.inside_eq e hr
  have hshift {i : ℕ} :
      eraseBoundary r.val (s.firstRank + i) = s.firstRank + eraseBoundary r'.val i := by
    change eraseBoundary r.val (s.firstRank + i) =
      s.firstRank + eraseBoundary (r.val - s.firstRank) i
    unfold eraseBoundary
    split_ifs <;> omega
  have hb' : lift b = frozenErasedWindow e K η := by
    ext j
    rw [mem_lift, mem_frozenErasedWindow]
    constructor
    · rintro ⟨i, hi, _, he⟩
      simp only [b, frozenSurvivorWindow, Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨fun h => hi.2.1 (by have hj := congrArg Fin.val h; dsimp [r']; omega),
        eraseBoundary r'.val i, ?_, ?_⟩
      · rw [inside]; exact hi.2.2
      · rw [inside, he, hshift]
    · rintro ⟨hne, i, hi, he⟩
      have him : j.val ≠ r.val := fun h => hne (Fin.ext h)
      have hi' := candidate_lt_count hi
      have hj := (eraseBoundary_mem_Ico (a := s.firstRank) (b := s.firstRank + s.count) him).2
        (by rw [← e.start, ← e.finish, he]; omega)
      let u := j.val - s.firstRank
      have hu : j.val = s.firstRank + u := by dsimp [u]; omega
      have huil : u < s.count := by omega
      refine ⟨u, ?_, huil, hu⟩
      simp only [b, frozenSurvivorWindow, Finset.mem_filter, Finset.mem_range]
      refine ⟨huil, fun h => him (by dsimp [r'] at h; omega), ?_⟩
      rw [hu, hshift, inside] at he
      simpa only [Nat.add_left_cancel he] using (inside ▸ hi)
  have hmap : ((lift a ∪ lift b) \ (lift a ∩ lift b)) = lift ((a ∪ b) \ (a ∩ b)) := by
    ext j
    simp only [mem_lift, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨i, hi, hil, he⟩ | ⟨i, hi, hil, he⟩, hn⟩
      · exact ⟨i, ⟨Or.inl hi, fun hb => hn ⟨⟨i, hi, hil, he⟩, ⟨i, hb.2, hil, he⟩⟩⟩, hil, he⟩
      · exact ⟨i, ⟨Or.inr hi, fun hb => hn ⟨⟨i, hb.1, hil, he⟩, ⟨i, hi, hil, he⟩⟩⟩, hil, he⟩
    · rintro ⟨i, ⟨hi, hn⟩, hil, he⟩
      refine ⟨hi.elim (fun h => Or.inl ⟨i, h, hil, he⟩) (fun h => Or.inr ⟨i, h, hil, he⟩), ?_⟩
      rintro ⟨⟨j, hj, _, hj'⟩, k, hk, _, hk'⟩
      exact hn ⟨by rwa [show j = i by omega] at hj, by rwa [show k = i by omega] at hk⟩
  have card_lift (c : Finset ℕ) : (lift c).card ≤ c.card := by
    dsimp only [lift]
    rw [Finset.card_map]
    apply Finset.card_le_card_of_injOn (fun i : Fin s.count => i.val)
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ he
      exact Fin.ext he
  dsimp only
  rw [← ha, ← hb', hmap]
  exact (card_lift _).trans (frozenWindowDisagreement_card K η s r' hK)

end OnlineListLabeling

/- Solutions/FixedAmbientMoves.lean -/
namespace OnlineListLabeling

open Counterexample

/-- Changed survivors, indexed by rank before deletion. -/
noncomputable def frozenMoves {n : ℕ} (r : Fin (n + 1)) (s t : Subproblem)
    (large small : ZenoTree) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j =>
    j ≠ r ∧ (s.firstRank ≤ j.val ∧ j.val < s.firstRank + s.count) ∧
      large.slot (j.val - s.firstRank) ≠ small.slot (eraseBoundary r.val j.val - t.firstRank)

theorem frozenMoves_card_le {n : ℕ} (r : Fin (n + 1)) (s t : Subproblem)
    (large small : ZenoTree) :
    (frozenMoves r s t large small).card ≤ s.count := by
  classical
  have hmem : ∀ j ∈ frozenMoves r s t large small,
      s.firstRank ≤ j.val ∧ j.val < s.firstRank + s.count := by
    intro j hj
    exact (Finset.mem_filter.mp hj).2.2.1
  let f : Fin (n + 1) → ℕ := fun j => j.val - s.firstRank
  calc
    _ ≤ (Finset.range s.count).card := by
      apply Finset.card_le_card_of_injOn f
      · intro j hj
        change f j ∈ Finset.range s.count
        rw [Finset.mem_range]
        have := hmem j hj
        dsimp [f]
        omega
      · intro i hi j hj he
        have := hmem i hi
        have := hmem j hj
        apply Fin.ext
        dsimp [f] at he
        omega
    _ = _ := Finset.card_range _

theorem frozenMoves_offPath {n : ℕ} (r : Fin (n + 1)) {s t : Subproblem}
    (e : ErasedInterval r s t) (hoff : r.val < s.firstRank ∨ s.firstRank + s.count ≤ r.val)
    (K fuel : ℕ) (η : ℝ) (p : Priority) :
    frozenMoves r s t (buildZenoTree K η p fuel s) (buildZenoTree K η (p.erase r) fuel t) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hne, hi, hm⟩ := (Finset.mem_filter.mp hj).2
  have hj' : eraseBoundary r.val j.val - t.firstRank = j.val - s.firstRank := by
    rw [e.start]
    unfold eraseBoundary
    split_ifs <;> omega
  exact hm (by rw [hj']; exact frozenOffPathSlots K fuel η p e hoff _)

theorem frozenMoves_split {n kl ks : ℕ} (r : Fin (n + 1)) {s t : Subproblem}
    (e : ErasedInterval r s t) (el : ErasedInterval r (leftSubproblem s kl) (leftSubproblem t ks))
    (hkl : kl ≤ s.count) (hks : ks ≤ t.count) (l₁ l₂ u₁ u₂ : ZenoTree) :
    frozenMoves r s t (.branch s kl l₁ u₁) (.branch t ks l₂ u₂) =
      frozenMoves r (leftSubproblem s kl) (leftSubproblem t ks) l₁ l₂ ∪
      frozenMoves r (rightSubproblem s kl) (rightSubproblem t ks) u₁ u₂ := by
  ext j
  simp only [frozenMoves, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  by_cases hne : j = r
  · simp [hne]
  simp only [eq_true (show j ≠ r from hne), true_and]
  have hval : j.val ≠ r.val := fun h => hne (Fin.ext h)
  have hleft := eraseBoundary_mem_Ico (a := s.firstRank) (b := s.firstRank + kl) hval
  rw [← e.start] at hleft
  have hbound : eraseBoundary r.val (s.firstRank + kl) = t.firstRank + ks := el.finish.symm
  rw [hbound] at hleft
  simp only [leftSubproblem, rightSubproblem, ZenoTree.slot]
  by_cases hlow : s.firstRank ≤ j.val
  · have hlow' : t.firstRank ≤ eraseBoundary r.val j.val := by
      rw [e.start]
      exact eraseBoundary_mono _ hlow
    by_cases hsplit : j.val < s.firstRank + kl
    · have hsplit' := (hleft.mp ⟨hlow, hsplit⟩).2
      rw [if_pos (by omega), if_pos (by omega)]
      constructor
      · rintro ⟨_, hm⟩
        exact Or.inl ⟨⟨hlow, hsplit⟩, hm⟩
      · rintro (⟨_, hm⟩ | ⟨hb, _⟩)
        · exact ⟨⟨hlow, by omega⟩, hm⟩
        · omega
    · have hsplit' : t.firstRank + ks ≤ eraseBoundary r.val j.val := by
        by_contra! h
        exact hsplit (hleft.mpr ⟨hlow', h⟩).2
      rw [if_neg (by omega), if_neg (by omega), Nat.sub_sub, Nat.sub_sub]
      constructor
      · rintro ⟨hh, hm⟩
        exact Or.inr ⟨⟨by omega, by omega⟩, hm⟩
      · rintro (⟨hb, _⟩ | ⟨hh, hm⟩)
        · exact False.elim (hsplit hb.2)
        · exact ⟨⟨hlow, by omega⟩, hm⟩
  · have hnleft : ¬ s.firstRank + kl ≤ j.val := by omega
    simp [hlow, hnleft]


/-- Charge a node only if it contains the deleted rank and the paired recursion stops there. -/
noncomputable def frozenCharge {n : ℕ} (K : ℕ) (η : ℝ) (r : Fin (n + 1))
    (s : Subproblem) (π : Equiv.Perm (Fin (n + 1))) : ℝ :=
  if hb : s.firstRank + s.count ≤ n + 1 then
    if s.firstRank ≤ r.val ∧ r.val < s.firstRank + s.count then
      (s.count : ℝ) * frozenStop (frozenNativeWindow K (n+1) η s hb)
        (frozenErasedWindow (ErasedInterval.canonical r s hb) K η) π
    else 0
  else 0

theorem frozenCharge_nonneg {n : ℕ} (K : ℕ) (η : ℝ) (r : Fin (n + 1))
    (s : Subproblem) (π : Equiv.Perm (Fin (n + 1))) :
    0 ≤ frozenCharge K η r s π := by
  unfold frozenCharge frozenStop
  split <;> (try split) <;> (try split) <;> (try split) <;> positivity

def frozenLevelPerm {M K : ℕ} (table : PriorityTable M K) (i : ℕ) : Equiv.Perm (Fin K) :=
  if h : i < Nat.log2 M + 1 then table ⟨i, h⟩ else Equiv.refl _

noncomputable def treeCharge (f : Subproblem → ℝ) (t : ZenoTree) : ℝ :=
  match t with
  | .leaf s => f s
  | .branch s _ l u => f s + (treeCharge f l + treeCharge f u)

theorem treeCharge_nonneg {f : Subproblem → ℝ} (hf : ∀ s, 0 ≤ f s) :
    ∀ t, 0 ≤ treeCharge f t
  | .leaf s => hf s
  | .branch s _ l u => add_nonneg (hf s) (add_nonneg (treeCharge_nonneg hf l) (treeCharge_nonneg hf u))

theorem treeCharge_root_le {f : Subproblem → ℝ} (hf : ∀ s, 0 ≤ f s) (t : ZenoTree) :
    f t.root ≤ treeCharge f t := by
  cases t with
  | leaf s => rfl
  | branch s k l u =>
      exact le_add_of_nonneg_right (add_nonneg (treeCharge_nonneg hf l) (treeCharge_nonneg hf u))

theorem buildZenoTree_root (K : ℕ) (η : ℝ) (p : Priority) (fuel : ℕ) (s : Subproblem) :
    (buildZenoTree K η p fuel s).root = s := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [buildZenoTree]; split <;> rfl

theorem frozenNoExhaustion (M K : ℕ) (η : ℝ) (s : Subproblem)
    (hK : 32 ≤ K) (hη : 0 < η) (hη' : η < 1) (hfit : (1 + η) * (K : ℝ) ≤ M)
    (hl : Nat.log2 M + 1 ≤ s.level) (hs : 0 < s.slack K η) : False := by
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hm : M ≠ 0 := by
    intro h0
    simp only [h0, Nat.cast_zero] at hfit
    exact (not_le_of_gt (mul_pos (by linarith) hk)) hfit
  have hpow : (M : ℝ) < (2 : ℝ)^s.level := by
    exact_mod_cast (Nat.log2_lt hm).mp (show M.log2 < s.level by omega)
  have hd : |s.density K - 1| < η / 2 := by
    change 0 < η / 2 - |s.density K - 1| at hs
    linarith
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hd
  have hpos : 0 < (K : ℝ) / (2 : ℝ)^s.level := by positivity
  have hz : s.count ≠ 0 := by
    intro h
    simp [Subproblem.density, h] at hlo
    linarith
  have hv : (s.count : ℝ) * (2 : ℝ)^s.level < (1 + η/2) * (K : ℝ) := by
    have hd' : s.density K < 1 + η/2 := by linarith
    unfold Subproblem.density at hd'
    have x := (div_lt_iff₀ hpos).mp hd'
    rw [← mul_div_assoc] at x
    exact (lt_div_iff₀ (by positivity)).mp x
  have hlow : (2 : ℝ)^s.level ≤ (s.count : ℝ) * (2 : ℝ)^s.level := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ s.count by exact_mod_cast (show 1 ≤ s.count by omega))
      (show (0 : ℝ) ≤ 2^s.level by positivity))
  have hu : (1 + η/2) * (K : ℝ) ≤ (1 + η) * (K : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hk.le
  exact (lt_irrefl (M : ℝ)) (hpow.trans_le (hlow.trans (hv.le.trans (hu.trans hfit))))

/-- A shared pivot routes every changed survivor into the corresponding child.
A failed split pays for the entire block. -/
theorem frozenMoves_le_treeCharge (M n : ℕ) (η : ℝ) (r : Fin (n + 1))
    (table : PriorityTable M (n + 1)) (hK : 32 ≤ n + 1) (hη : 0 < η) (hη' : η < 1)
    (hfit : (1 + η) * (n + 1 : ℕ) ≤ M) :
    ∀ fuel s t, ErasedInterval r s t → s.level + fuel = Nat.log2 M + 1 →
      0 < s.slack (n + 1) η →
      (↑(frozenMoves r s t (buildZenoTree (n+1) η table.priority fuel s)
        (buildZenoTree (n+1) η (table.priority.erase r) fuel t)).card : ℝ) ≤
        treeCharge (fun u => frozenCharge (n+1) η r u (frozenLevelPerm table u.level))
          (buildZenoTree (n+1) η table.priority fuel s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t _ hl hs
    exact (frozenNoExhaustion M _ η s hK hη hη' hfit (by omega) hs).elim
  | succ fuel ih =>
    intro s t e hl hs
    let f := fun u => frozenCharge (n+1) η r u (frozenLevelPerm table u.level)
    have hf : ∀ u, 0 ≤ f u := fun u => frozenCharge_nonneg _ _ _ _ _
    by_cases hr : s.firstRank ≤ r.val ∧ r.val < s.firstRank + s.count
    swap
    · rw [frozenMoves_offPath r e (by omega)]
      simpa using treeCharge_nonneg hf (buildZenoTree (n+1) η table.priority (fuel+1) s)
    let a := frozenNativeWindow (n+1) (n+1) η s e.bound
    let b := frozenErasedWindow e (n+1) η
    let π := frozenLevelPerm table s.level
    have hfroot : f s = (s.count : ℝ) * frozenStop a b π := by
      have ht := ErasedInterval.eq_erasedSubproblem e
      subst t
      simp only [f, frozenCharge, dif_pos e.bound, if_pos hr, a, b, π]
    have hroot := treeCharge_root_le hf (buildZenoTree (n+1) η table.priority (fuel+1) s)
    rw [buildZenoTree_root] at hroot
    have chargeAll (h : frozenStop a b π = 1) :
        (↑(frozenMoves r s t (buildZenoTree (n+1) η table.priority (fuel+1) s)
          (buildZenoTree (n+1) η (table.priority.erase r) (fuel+1) t)).card : ℝ) ≤
          treeCharge f (buildZenoTree (n+1) η table.priority (fuel+1) s) := by
      apply le_trans _ hroot
      rw [hfroot, h, mul_one]
      exact_mod_cast frozenMoves_card_le _ _ _ _ _
    by_cases hc : 4 < a.card ∧ 4 < b.card
    swap
    · exact chargeAll (dif_neg hc)
    let ha := Finset.card_pos.mp (by omega : 0 < a.card)
    let hb := Finset.card_pos.mp (by omega : 0 < b.card)
    by_cases hp : pivot a ha π = pivot b hb π
    swap
    · exact chargeAll (by simp only [frozenStop, dif_pos hc, if_pos hp])
    have ha' : 4 < (s.candidates (n+1) η).length := by
      simpa only [a, frozenNativeWindow_card] using hc.1
    have hb' : 4 < (t.candidates (n+1) η).length := by
      simpa only [b, frozenErasedWindow_card] using hc.2
    have hl' : s.level < Nat.log2 M + 1 := by omega
    have hscore (j : Fin (n + 1)) : table.priority s.level j.val = (π j).val := by
      simp only [PriorityTable.priority, π, frozenLevelPerm, dif_pos hl', dif_pos j.isLt]
    obtain ⟨kl, hkl, ks, hks, _, _, el, eu, hbl, hbs⟩ :=
      frozenCommonPivot_build_splits e (n+1) η table.priority π hscore ha' hb' ha hb hp fuel
    have hsl := frozenChildrenSlack (n+1) η s kl hK hs hkl
    have hleft := ih _ _ el (by dsimp [leftSubproblem]; omega) hsl.1
    have hright := ih _ _ eu (by dsimp [rightSubproblem]; omega) hsl.2
    rw [hbl, hbs, frozenMoves_split r e el
      (Counterexample.mem_candidates.mp hkl).1 (Counterexample.mem_candidates.mp hks).1]
    change _ ≤ f s + (_ + _)
    refine le_trans ?_ (le_add_of_nonneg_left (hf s))
    apply le_trans _ (add_le_add hleft hright)
    exact_mod_cast Finset.card_union_le _ _

end OnlineListLabeling

/- Solutions/FixedAmbientLevelAccounting.lean -/
namespace OnlineListLabeling

open Counterexample

private theorem treeCharge_levelSum (K : ℕ) (η : ℝ) (p : Priority) (f : Subproblem → ℝ) :
    ∀ fuel s, treeCharge f (buildZenoTree K η p fuel s) =
      ∑ i ∈ Finset.range (fuel + 1), (((buildZenoTree K η p fuel s).levelNodes i).map f).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro s
    simp [treeCharge, buildZenoTree, ZenoTree.levelNodes, ZenoTree.root]
  | succ fuel ih =>
    intro s
    rw [Finset.sum_range_succ']
    simp only [ZenoTree.levelNodes, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, buildZenoTree]
    split
    · simp [treeCharge, ZenoTree.levelNodes, ZenoTree.root]
    · simp only [treeCharge, ZenoTree.levelNodes, ZenoTree.root, List.map_append, List.sum_append,
        Finset.sum_add_distrib, ih]
      exact add_comm _ _

theorem frozenRootSlack (M K : ℕ) (η : ℝ) (hK : K ≠ 0) (hη : 0 < η) :
    0 < (⟨0, 0, K, 0, M⟩ : Subproblem).slack K η := by
  simp [Subproblem.slack, Subproblem.density, margin, show (K : ℝ) ≠ 0 by exact_mod_cast hK]
  positivity

theorem editCost_eq_frozenMoves {n : ℕ} (r : Fin (n + 1)) (M : ℕ) (large small : ZenoTree) :
    editCost r (fun i => small.slot i.val) (fun i => large.slot i.val) =
      1 + (frozenMoves r ⟨0, 0, n+1, 0, M⟩ ⟨0, 0, n, 0, M⟩ large small).card := by
  classical
  let f := r.succAboveOrderEmb.toEmbedding
  have he : frozenMoves r ⟨0, 0, n+1, 0, M⟩ ⟨0, 0, n, 0, M⟩ large small =
      (Finset.univ.filter fun i : Fin n => small.slot i.val ≠ large.slot (r.succAbove i).val).map f := by
    ext j
    simp only [frozenMoves, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Nat.zero_le, Nat.zero_add, Nat.sub_zero, j.isLt]
    constructor
    · rintro ⟨hne, hm⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨i, by rwa [eraseBoundary_succAbove, ne_comm] at hm, rfl⟩
    · rintro ⟨i, hm, rfl⟩
      refine ⟨Fin.succAbove_ne _ _, ?_⟩
      change large.slot (r.succAbove i).val ≠ small.slot (eraseBoundary r.val (r.succAbove i).val)
      rwa [eraseBoundary_succAbove, ne_comm]
  simp only [editCost, he, Finset.card_map]

theorem fixedAmbientPair_charge (M k : ℕ) (η : ℝ) (r : Fin (k+1))
    (t : PriorityTable M (k+1)) (hK : 32 ≤ k+1) (hη : 0 < η) (hη' : η < 1)
    (hprod : 2 < η * (k+1 : ℕ)) (hfit : (1 + η) * (k+1 : ℕ) ≤ M) :
    let pair := fixedAmbientPair M k η r t
    (editCost r pair.1 pair.2 : ℝ) ≤
      1 + ∑ i ∈ Finset.range (Nat.log2 (k+1) + 2),
        (((zenoTree M (k+1) η t.priority).levelNodes i).map
          fun s => frozenCharge (k+1) η r s (frozenLevelPerm t s.level)).sum := by
  simp only [fixedAmbientPair, fixedAmbientLayout, if_neg (show ¬ (k+1 < 32 ∨ η * (k+1 : ℕ) ≤ 2)
    by push Not; exact ⟨by omega, hprod⟩)]
  rw [editCost_eq_frozenMoves r M]
  push_cast
  apply add_le_add_right
  let f := fun s => frozenCharge (k+1) η r s (frozenLevelPerm t s.level)
  refine (frozenMoves_le_treeCharge M k η r t hK hη hη' hfit _ _ _
    (ErasedInterval.root M k r) (by simp) (frozenRootSlack M _ η (by omega) hη)).trans_eq ?_
  rw [treeCharge_levelSum]
  have hKM : k+1 ≤ M := by
    exact_mod_cast (show ((k+1 : ℕ) : ℝ) ≤ M from
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 1+η)).trans hfit)
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by
    have hl := (Nat.le_log2 (show M ≠ 0 by omega)).mpr
      ((Nat.log2_self_le (show k+1 ≠ 0 by omega)).trans hKM)
    omega))
  intro i hi hi'
  have hnil : (zenoTree M (k+1) η t.priority).levelNodes i = [] := by
    by_contra h
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h
    have hd := frozenTreeLevelDepth M _ i η t.priority hK hη hη'.le s hs
    simp only [Finset.mem_range, not_lt] at hi'
    omega
  change (List.map f ((zenoTree M (k+1) η t.priority).levelNodes i)).sum = 0
  simp [hnil]

end OnlineListLabeling

/- Solutions/FixedAmbientExpectations.lean -/
namespace OnlineListLabeling

open Counterexample

private theorem mean_add_terms {α : Type} [Fintype α] (f g : α → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

private theorem mean_list_terms {α β : Type} [Fintype α] (f : α → β → ℝ) (l : List β) :
    mean (fun a => (l.map (f a)).sum) = (l.map fun b => mean (fun a => f a b)).sum := by
  induction l with
  | nil => simp [mean]
  | cons b l ih => simp only [List.map_cons, List.sum_cons, mean_add_terms, ih]

private theorem mean_finset_terms {α β : Type} [Fintype α] (s : Finset β) (f : α → β → ℝ) :
    mean (fun a => ∑ b ∈ s, f a b) = ∑ b ∈ s, mean (fun a => f a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mean]
  | insert b s hb ih => simp only [Finset.sum_insert hb, mean_add_terms, ih]

private theorem mean_swap_terms {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    mean (fun a => mean (f a)) = mean (fun b => mean (fun a => f a b)) := by
  simp only [mean, Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card β : ℝ)]

private theorem intervalCard {k : ℕ} (s : Subproblem) (hs : s.firstRank + s.count ≤ k + 1) :
    (Finset.univ.filter (fun r : Fin (k+1) =>
      s.firstRank ≤ r.val ∧ r.val < s.firstRank + s.count)).card = s.count := by
  let f : Fin s.count ↪ Fin (k+1) := ⟨fun j => ⟨s.firstRank + j.val, by have := j.isLt; omega⟩,
    fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  have he : (Finset.univ.filter (fun r : Fin (k+1) =>
      s.firstRank ≤ r.val ∧ r.val < s.firstRank + s.count)) =
      Finset.univ.map f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hr
      exact ⟨⟨r.val - s.firstRank, by omega⟩, Fin.ext (by
        change s.firstRank + (r.val - s.firstRank) = r.val; omega)⟩
    · rintro ⟨j, rfl⟩
      have := j.isLt
      change s.firstRank ≤ s.firstRank + j.val ∧ s.firstRank + j.val < s.firstRank + s.count
      omega
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem meanFrozenCharge_le {k : ℕ} (η : ℝ) (s : Subproblem)
    (hK : 32 ≤ k + 1) (hη : η ≤ 1)
    (hs : 0 < s.slack (k+1) η) (hb : s.firstRank + s.count ≤ k + 1) :
    mean (fun π : Equiv.Perm (Fin (k+1)) => mean (fun r => frozenCharge (k+1) η r s π)) ≤
      36 * Real.sqrt (logCost (k+1)) * ((s.slack (k+1) η)⁻¹ / (2 : ℝ)^s.level) := by
  let inside := fun r : Fin (k+1) => s.firstRank ≤ r.val ∧ r.val < s.firstRank+s.count
  let c : ℝ := s.count * (16 / ((s.candidates (k+1) η).length + 1))
  rw [mean_swap_terms (fun π r => frozenCharge (k+1) η r s π)]
  have hpoint (r : Fin (k+1)) :
      mean (fun π => frozenCharge (k+1) η r s π) ≤ if inside r then c else 0 := by
    by_cases hr : inside r
    · have hr' : s.firstRank ≤ r.val ∧ r.val < s.firstRank+s.count := hr
      simp only [frozenCharge, dif_pos hb, if_pos hr, if_pos hr']
      rw [mean_mul_left]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := frozenStop_bound _ _ (frozenErasedWindow_sdiff_card
        (ErasedInterval.canonical r s hb) (k+1) η hK hr)
      simpa only [frozenNativeWindow_card] using h
    · have hr' : ¬ (s.firstRank ≤ r.val ∧ r.val < s.firstRank+s.count) := hr
      simp [frozenCharge, hb, hr, hr', mean]
  refine (mean_mono hpoint).trans ?_
  have hm : mean (fun r => if inside r then c else 0) = ((s.count : ℝ) / (k+1 : ℕ)) * c := by
    unfold mean
    rw [← Finset.sum_filter, Finset.sum_const, intervalCard s hb, nsmul_eq_mul, Fintype.card_fin]
    ring
  rw [hm]
  exact frozenWeightedNodeEnvelope _ _ _ hK hη hs

private theorem frozenNodes_bound (K : ℕ) (η : ℝ) (p : Priority) :
    ∀ fuel root, ∀ i s, s ∈ (buildZenoTree K η p fuel root).levelNodes i →
      root.firstRank + root.count ≤ K → s.firstRank + s.count ≤ K := by
  intro fuel
  induction fuel with
  | zero =>
    intro root i s hs hb
    cases i with
    | zero =>
      have h : s = root := by simpa [buildZenoTree, ZenoTree.levelNodes, ZenoTree.root] using hs
      simpa [h] using hb
    | succ i => simp [buildZenoTree, ZenoTree.levelNodes] at hs
  | succ fuel ih =>
    intro root i s hs hb
    cases i with
    | zero =>
      have h : s = root := by simpa [ZenoTree.levelNodes, buildZenoTree_root] using hs
      simpa [h] using hb
    | succ i =>
      by_cases hn : (root.candidates K η).length ≤ 4
      · simp [buildZenoTree, hn, ZenoTree.levelNodes] at hs
      let j := (root.candidates K η).foldl (fun a b =>
        if p root.level (root.firstRank+b) < p root.level (root.firstRank+a) then b else a)
        ((root.candidates K η).headD 0)
      have hj : j < root.count := (Counterexample.mem_candidates.mp (frozenPivot_mem K η p root hn)).1
      let l := leftSubproblem root (j+1)
      let u := rightSubproblem root (j+1)
      have hsplit : buildZenoTree K η p (fuel+1) root =
          .branch root (j+1) (buildZenoTree K η p fuel l) (buildZenoTree K η p fuel u) := by
        simp only [buildZenoTree, if_neg hn, j, l, u, leftSubproblem, rightSubproblem]
      rw [hsplit, ZenoTree.levelNodes, List.mem_append] at hs
      rcases hs with hs | hs
      · exact ih _ _ _ hs (by dsimp [l, leftSubproblem]; omega)
      · exact ih _ _ _ hs (by dsimp [u, rightSubproblem]; omega)

/-- Only permutations at earlier levels determine the level's subproblems. -/
private theorem frozenNodes_prefix (K : ℕ) (η : ℝ) (p q : Priority) :
    ∀ fuel root i, (∀ d < root.level + i, p d = q d) →
      (buildZenoTree K η p fuel root).levelNodes i =
        (buildZenoTree K η q fuel root).levelNodes i := by
  intro fuel
  induction fuel with
  | zero => intro root i _; rfl
  | succ fuel ih =>
    intro root i h
    cases i with
    | zero => simp only [ZenoTree.levelNodes, buildZenoTree_root]
    | succ i =>
      by_cases hn : (root.candidates K η).length ≤ 4
      · simp only [buildZenoTree, if_pos hn]
      let j := (root.candidates K η).foldl (fun a b =>
        if p root.level (root.firstRank+b) < p root.level (root.firstRank+a) then b else a)
        ((root.candidates K η).headD 0)
      let l := leftSubproblem root (j+1)
      let u := rightSubproblem root (j+1)
      have hpq : p root.level = q root.level := h _ (by omega)
      have hsplitP : buildZenoTree K η p (fuel+1) root =
          .branch root (j+1) (buildZenoTree K η p fuel l) (buildZenoTree K η p fuel u) := by
        simp only [buildZenoTree, if_neg hn, j, l, u, leftSubproblem, rightSubproblem]
      have hsplitQ : buildZenoTree K η q (fuel+1) root =
          .branch root (j+1) (buildZenoTree K η q fuel l) (buildZenoTree K η q fuel u) := by
        simp only [buildZenoTree, if_neg hn, j, l, u, leftSubproblem, rightSubproblem, hpq]
      rw [hsplitP, hsplitQ, ZenoTree.levelNodes, ZenoTree.levelNodes,
        ih l i (by simpa only [l, leftSubproblem, Nat.add_assoc, Nat.add_comm 1 i] using h),
        ih u i (by simpa only [u, rightSubproblem, Nat.add_assoc, Nat.add_comm 1 i] using h)]

private def prefixPriority {i K : ℕ} (entries : Fin i → Equiv.Perm (Fin K)) : Priority :=
  fun d j => if hd : d < i then if hj : j < K then (entries ⟨d, hd⟩ ⟨j, hj⟩).val else 0 else 0


private theorem mean_one {α : Type} [Fintype α] [Nonempty α] :
    mean (fun _ : α => (1 : ℝ)) = 1 := by
  simp [mean]

private theorem inverseSlackSum_mul (K : ℕ) (η : ℝ) (i : ℕ) (l : List Subproblem) (C : ℝ) :
    (l.map fun s => C * ((s.slack K η)⁻¹ / (2 : ℝ)^i)).sum =
      C * ((l.map fun s => (s.slack K η)⁻¹).sum / (2 : ℝ)^i) := by
  rw [List.sum_map_mul_left]
  congr 1
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

theorem fixedAmbientLevel_charge (M k i : ℕ) (η : ℝ)
    (hK : 32 ≤ k+1) (hη : 0 < η) (hη' : η < 1)
    (hfit : (1 + η) * (k+1 : ℕ) ≤ M) :
    mean (fun t : PriorityTable M (k+1) => mean (fun r =>
      (((zenoTree M (k+1) η t.priority).levelNodes i).map
        fun s => frozenCharge (k+1) η r s (frozenLevelPerm t s.level)).sum)) ≤
      36 * Real.sqrt (logCost (k+1)) *
        mean (fun t : PriorityTable M (k+1) =>
          (((zenoTree M (k+1) η t.priority).levelNodes i).map
            fun s => (s.slack (k+1) η)⁻¹).sum / (2 : ℝ)^i) := by
  let root : Subproblem := ⟨0, 0, k+1, 0, M⟩
  have hroot := frozenRootSlack M (k+1) η (by omega) hη
  let L := Nat.log2 M + 1
  have hslack (p : Priority) (s : Subproblem)
      (hs : s ∈ (zenoTree M (k+1) η p).levelNodes i) :
      0 < s.slack (k+1) η ∧ s.level = i := by
    simpa only [root, Nat.zero_add] using
      frozenLevelNodes_slack (k+1) η p hK L root hroot i s hs
  by_cases hi : i < L
  swap
  · have hnil (t : PriorityTable M (k+1)) : (zenoTree M (k+1) η t.priority).levelNodes i = [] := by
      by_contra h
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨hsp, hsi⟩ := hslack _ s hs
      exact frozenNoExhaustion M _ η s hK hη hη' hfit (by omega) hsp
    simp [hnil, mean]
  let pref := fun (t : PriorityTable M (k+1)) (j : Fin i) => t (j.castLE (by omega))
  let nodes := fun (p : Fin i → Equiv.Perm (Fin (k+1))) =>
    (zenoTree M (k+1) η (prefixPriority p)).levelNodes i
  have hnodes (t : PriorityTable M (k+1)) :
      (zenoTree M (k+1) η t.priority).levelNodes i = nodes (pref t) := by
    apply frozenNodes_prefix (k+1) η t.priority (prefixPriority (pref t)) L root i
    intro d hd
    change d < 0 + i at hd
    have hdi : d < i := by omega
    have hdL : d < Nat.log2 M + 1 := lt_trans hdi hi
    funext j
    simp only [PriorityTable.priority, prefixPriority, dif_pos hdL, dif_pos hdi, pref]
    rfl
  let charge := fun (p : Fin i → Equiv.Perm (Fin (k+1))) (π : Equiv.Perm (Fin (k+1))) =>
    mean (fun r => ((nodes p).map (fun s => frozenCharge (k+1) η r s π)).sum)
  let prices := fun (p : Fin i → Equiv.Perm (Fin (k+1))) =>
    ((nodes p).map (fun s => (s.slack (k+1) η)⁻¹)).sum / (2 : ℝ)^i
  let C : ℝ := 36 * Real.sqrt (logCost (k+1))
  have hlhs : mean (fun t : PriorityTable M (k+1) => mean (fun r =>
        (((zenoTree M (k+1) η t.priority).levelNodes i).map
          fun s => frozenCharge (k+1) η r s (frozenLevelPerm t s.level)).sum)) =
        mean (fun p => mean (charge p)) := by
    rw [← meanPriorityLevel hi charge]
    congr 1
    funext t
    change _ = charge (pref t) (t ⟨i, hi⟩)
    unfold charge
    congr 1
    funext r
    rw [← hnodes]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    rw [(hslack t.priority s hs).2]
    have hiM : i < Nat.log2 M + 1 := hi
    simp only [frozenLevelPerm, dif_pos hiM]
  have hrhs : mean (fun t : PriorityTable M (k+1) =>
        (((zenoTree M (k+1) η t.priority).levelNodes i).map
          fun s => (s.slack (k+1) η)⁻¹).sum / (2 : ℝ)^i) = mean prices := by
    rw [← mean_prefix (le_of_lt hi) prices]
    congr 1
    funext t
    change _ = prices (pref t)
    simp only [prices, hnodes]
  rw [hlhs, hrhs]
  change _ ≤ C * mean prices
  rw [← mean_mul_left]
  apply mean_mono
  intro p
  simp only [charge, mean_list_terms]
  rw [← inverseSlackSum_mul]
  apply List.sum_le_sum
  intro s hs
  obtain ⟨hsp, hsi⟩ := hslack (prefixPriority p) s hs
  rw [← hsi]
  exact meanFrozenCharge_le η s hK hη'.le hsp
    (frozenNodes_bound (k+1) η (prefixPriority p) L root i s hs (by simp [root]))

theorem fixedAmbientLevelSum :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M k : ℕ) (η : ℝ), 32 ≤ k + 1 → 0 < η → η < 1 → 2 < η * (k + 1 : ℕ) →
        (1 + η) * (k + 1 : ℕ) ≤ M →
        mean (fixedAmbientEditCost M k η) ≤ 1 + D * Real.sqrt (logCost (k + 1)) *
          ∑ i ∈ Finset.range (Nat.log2 (k + 1) + 2),
            mean (fun t : PriorityTable M (k + 1) =>
              (((zenoTree M (k + 1) η t.priority).levelNodes i).map
                fun s => (s.slack (k + 1) η)⁻¹).sum / (2 : ℝ) ^ i) := by
  refine ⟨36, by norm_num, ?_⟩
  intro M k η hK hη hη' hprod hfit
  let levels := Finset.range (Nat.log2 (k+1) + 2)
  let atLevel := fun (t : PriorityTable M (k+1)) (r : Fin (k+1)) (i : ℕ) =>
    (((zenoTree M (k+1) η t.priority).levelNodes i).map
      fun s => frozenCharge (k+1) η r s (frozenLevelPerm t s.level)).sum
  have hcost :
      mean (fixedAmbientEditCost M k η) ≤
        mean (fun t => mean (fun r => 1 + ∑ i ∈ levels, atLevel t r i)) := by
    unfold fixedAmbientEditCost
    rw [mean_swap_terms]
    exact mean_mono (fun t => mean_mono (fun r => fixedAmbientPair_charge M k η r t hK hη hη' hprod hfit))
  refine hcost.trans ?_
  simp only [mean_add_terms, mean_one, mean_finset_terms]
  apply add_le_add_right
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => fixedAmbientLevel_charge M k i η hK hη hη' hfit

end OnlineListLabeling

/- Solutions/Sol_OnlineListLabeling_fixedAmbientLevelSum.lean -/
open OnlineListLabeling

theorem solution :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M k : ℕ) (η : ℝ), 32 ≤ k + 1 → 0 < η → η < 1 → 2 < η * (k + 1 : ℕ) →
        (1 + η) * (k + 1 : ℕ) ≤ M →
        mean (fixedAmbientEditCost M k η) ≤ 1 + D * Real.sqrt (logCost (k + 1)) *
          ∑ i ∈ Finset.range (Nat.log2 (k + 1) + 2),
            mean (fun t : PriorityTable M (k + 1) =>
              (((zenoTree M (k + 1) η t.priority).levelNodes i).map
                fun s => (s.slack (k + 1) η)⁻¹).sum / (2 : ℝ) ^ i) :=
  fixedAmbientLevelSum
