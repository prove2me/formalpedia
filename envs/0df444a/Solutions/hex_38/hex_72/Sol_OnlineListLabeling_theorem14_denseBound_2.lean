-- Prove2me | solution 2 for OnlineListLabeling.theorem14_denseBound
-- status  : ACCEPTED   (disprove)
-- author  : @ajhconway
-- created : 2026-12-04T00:23:41.107101+00:00
-- url     : https://prove2.me/submissions/83442224-c773-478f-8771-7cb7803a9cb5

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding
import Definitions.hex_ad.hex_0d.Def_OnlineListLabeling_Layouts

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

/- Counterexamples/PairedTrace.lean -/
namespace OnlineListLabeling.Counterexample

structure PairedState {n : ℕ} (r : Fin (n + 1)) where
  large : Subproblem
  small : Subproblem
  aligned : ErasedInterval r large small

namespace PairedState

variable {n : ℕ} {r : Fin (n + 1)}

private theorem splitAt {s : PairedState r} {θ : ℝ} {j : Fin (n + 1)}
    (hL : j ∈ nativeWindow (n + 1) θ s.large s.aligned.bound) (hS : j ∈ erasedWindow s.aligned θ) :
    let k := j.val - s.large.firstRank + 1
    let l := eraseBoundary r.val j.val - s.small.firstRank + 1
    ErasedInterval r (leftSubproblem s.large k) (leftSubproblem s.small l) ∧
      ErasedInterval r (rightSubproblem s.large k) (rightSubproblem s.small l) := by
  obtain ⟨kl, _, ks, _, hk, hl, heL, heR⟩ := s.aligned.commonPivot_splits θ hL hS
  have hl' : eraseBoundary r.val (s.large.firstRank + kl) = s.small.firstRank + ks := by
    rwa [← hk]
  simp only [hk, hl', Nat.add_sub_cancel_left, heL, heR, and_self]

private def child (s : PairedState r) (k l : ℕ)
    (h : ErasedInterval r (leftSubproblem s.large k) (leftSubproblem s.small l) ∧
         ErasedInterval r (rightSubproblem s.large k) (rightSubproblem s.small l)) (dir : Bool) :
    PairedState r :=
  if dir then ⟨rightSubproblem s.large k, rightSubproblem s.small l, h.2⟩
  else ⟨leftSubproblem s.large k, leftSubproblem s.small l, h.1⟩

theorem windowsNonempty (s : PairedState r) (θ : ℝ)
    (h : 4 < (s.large.candidates (n + 1) θ).length ∧ 4 < (s.small.candidates n θ).length) :
    (nativeWindow (n + 1) θ s.large s.aligned.bound).Nonempty ∧ (erasedWindow s.aligned θ).Nonempty := by
  constructor
  · rw [← Finset.card_pos, nativeWindow_card]; omega
  · rw [← Finset.card_pos, erasedWindow_card]; omega

/-- One step of the common-pivot path, with fresh priorities and a geometric direction. -/
noncomputable def step (s : PairedState r) (θ : ℝ) (π : Equiv.Perm (Fin (n + 1))) (dir : Bool) :
    Option (PairedState r) := by
  classical
  exact if h : 4 < (s.large.candidates (n + 1) θ).length ∧ 4 < (s.small.candidates n θ).length then
    let hL := (s.windowsNonempty θ h).1
    let hS := (s.windowsNonempty θ h).2
    let j := pivot (nativeWindow (n + 1) θ s.large s.aligned.bound) hL π
    if hp : j = pivot (erasedWindow s.aligned θ) hS π then
      have hmem : j ∈ erasedWindow s.aligned θ := by rw [hp]; exact pivot_mem _ _ _
      some (s.child _ _ (splitAt (pivot_mem _ hL π) hmem) dir)
    else none
  else none

theorem step_of_agree (s : PairedState r) (θ : ℝ) (π : Equiv.Perm (Fin (n + 1))) (dir : Bool)
    (h : 4 < (s.large.candidates (n + 1) θ).length ∧ 4 < (s.small.candidates n θ).length)
    {j : Fin (n + 1)}
    (hL : pivot (nativeWindow (n + 1) θ s.large s.aligned.bound) (s.windowsNonempty θ h).1 π = j)
    (hS : pivot (erasedWindow s.aligned θ) (s.windowsNonempty θ h).2 π = j) :
    ∃ t, s.step θ π dir = some t ∧
      t.large = if dir then rightSubproblem s.large (j.val - s.large.firstRank + 1)
        else leftSubproblem s.large (j.val - s.large.firstRank + 1) := by
  classical
  have hmemL : j ∈ nativeWindow (n + 1) θ s.large s.aligned.bound := by
    rw [← hL]; exact pivot_mem _ _ _
  have hmemS : j ∈ erasedWindow s.aligned θ := by
    rw [← hS]; exact pivot_mem _ _ _
  refine ⟨s.child _ _ (splitAt hmemL hmemS) dir, ?_, ?_⟩
  · simp [step, h, hL, hS]
  · cases dir <;> rfl

theorem step_of_union_min (s : PairedState r) (θ : ℝ) (π : Equiv.Perm (Fin (n + 1))) (dir : Bool)
    (h : 4 < (s.large.candidates (n + 1) θ).length ∧ 4 < (s.small.candidates n θ).length)
    (hU : (nativeWindow (n + 1) θ s.large s.aligned.bound ∪ erasedWindow s.aligned θ).Nonempty)
    (hj : pivot _ hU π ∈ nativeWindow (n + 1) θ s.large s.aligned.bound ∩ erasedWindow s.aligned θ) :
    ∃ t, s.step θ π dir = some t ∧
      t.large = if dir then rightSubproblem s.large ((pivot _ hU π).val - s.large.firstRank + 1)
        else leftSubproblem s.large ((pivot _ hU π).val - s.large.firstRank + 1) := by
  obtain ⟨hl, hs⟩ := Finset.mem_inter.mp hj
  exact s.step_of_agree θ π dir h
    (pivot_eq_of_subset (s.windowsNonempty θ h).1 hU Finset.subset_union_left π hl)
    (pivot_eq_of_subset (s.windowsNonempty θ h).2 hU Finset.subset_union_right π hs)

/-- A common-pivot step agrees with both canonical builders. -/
theorem step_matches (s : PairedState r) (θ : ℝ) (p : Priority)
    (π : Equiv.Perm (Fin (n + 1))) (dir : Bool) (fuel : ℕ)
    (hscore : ∀ j : Fin (n + 1), p s.large.level j.val = (π j).val)
    {t : PairedState r} (hstep : s.step θ π dir = some t) :
    t.large.level = s.large.level + 1 ∧
    geometricSubtree (buildZenoTree (n + 1) θ p (fuel + 1) s.large) 1 (fun _ => dir) =
      some (t.large.firstRank - s.large.firstRank, buildZenoTree (n + 1) θ p fuel t.large) ∧
    geometricSubtree (buildZenoTree n θ (retainedPriority r p) (fuel + 1) s.small) 1 (fun _ => dir) =
      some (t.small.firstRank - s.small.firstRank, buildZenoTree n θ (retainedPriority r p) fuel t.small) ∧
    s.large.firstRank ≤ t.large.firstRank ∧ s.small.firstRank ≤ t.small.firstRank := by
  classical
  unfold step at hstep
  split at hstep
  rename_i h
  · dsimp only at hstep
    split at hstep
    rename_i he
    · injection hstep with ht
      subst t
      obtain ⟨k, _, l, _, hk, hl, hL, hS, hlarge, hsmall⟩ :=
        commonPivot_build_splits s.aligned θ p π hscore h.1 h.2
          (s.windowsNonempty θ h).1 (s.windowsNonempty θ h).2 he fuel
      have hl' : eraseBoundary r.val (s.large.firstRank + k) = s.small.firstRank + l := by
        rwa [← hk]
      rw [hlarge, hsmall]
      cases dir <;> simp [child, hk, hl', leftSubproblem, rightSubproblem, geometricSubtree]
    · contradiction
  · contradiction

abbrev Sample (n : ℕ) := Equiv.Perm (Fin (n + 1)) × Bool

/-- A history is sampled level by level. A failed common-pivot test kills the path. -/
noncomputable def trace (r : Fin (n + 1)) (M : ℕ) (θ : ℝ) :
    (i : ℕ) → (Fin i → Sample n) → Option (PairedState r)
  | 0, _ => some ⟨⟨0, 0, n + 1, 0, M⟩, ⟨0, 0, n, 0, M⟩, ErasedInterval.root M n r⟩
  | i + 1, p => (trace r M θ i (Fin.init p)).bind fun s =>
      s.step θ (p (Fin.last i)).1 (p (Fin.last i)).2

theorem trace_snoc (r : Fin (n + 1)) (M : ℕ) (θ : ℝ) (i : ℕ)
    (p : Fin i → Sample n) (a : Sample n) :
    trace r M θ (i + 1) (Fin.snoc p a) =
      (trace r M θ i p).bind fun s => s.step θ a.1 a.2 := by
  simp only [trace, Fin.init_snoc, Fin.snoc_last]

/-- Recover both canonical subtrees from the shared priority-and-direction history. -/
theorem trace_matches (r : Fin (n + 1)) (M : ℕ) (θ : ℝ) (p : Priority)
    (i fuel : ℕ) (samples : Fin i → Sample n)
    (hscore : ∀ (d : Fin i) (j : Fin (n + 1)), p d.val j.val = ((samples d).1 j).val)
    {s : PairedState r} (htrace : trace r M θ i samples = some s) :
    s.large.level = i ∧
    geometricSubtree (buildZenoTree (n + 1) θ p (fuel + i) ⟨0, 0, n + 1, 0, M⟩)
      i (fun d => (samples d).2) = some (s.large.firstRank, buildZenoTree (n + 1) θ p fuel s.large) ∧
    geometricSubtree (buildZenoTree n θ (retainedPriority r p) (fuel + i) ⟨0, 0, n, 0, M⟩)
      i (fun d => (samples d).2) =
        some (s.small.firstRank, buildZenoTree n θ (retainedPriority r p) fuel s.small) := by
  induction i generalizing fuel s with
  | zero =>
    simp only [trace, Option.some.injEq] at htrace
    subst s
    simp only [Nat.add_zero, geometricSubtree, and_self]
  | succ i ih =>
    let a := samples (Fin.last i)
    let prev := Fin.init samples
    have hsplit : Fin.snoc prev a = samples := Fin.snoc_init_self _
    rw [← hsplit, trace_snoc] at htrace
    cases hs : trace r M θ i prev with
    | none => simp [hs] at htrace
    | some t =>
      rw [hs, Option.bind_some] at htrace
      have hpref (d : Fin i) (j : Fin (n + 1)) : p d.val j.val = ((prev d).1 j).val :=
        hscore d.castSucc j
      obtain ⟨hlevel, hlarge, hsmall⟩ := ih (fuel + 1) prev hpref hs
      have hlast (j : Fin (n + 1)) : p t.large.level j.val = (a.1 j).val := by
        rw [hlevel]
        exact hscore (Fin.last i) j
      obtain ⟨hlevel', hlarge', hsmall', hL, hS⟩ := t.step_matches θ p a.1 a.2 fuel hlast htrace
      have hdir : (fun d => (samples d).2) = Fin.snoc (fun d => (prev d).2) a.2 := by
        funext d
        induction d using Fin.lastCases with
        | last => simp [a]
        | cast j => simp [prev, Fin.init]
      have hfuel : fuel + (i + 1) = fuel + 1 + i := by omega
      refine ⟨hlevel'.trans (congrArg (· + 1) hlevel), ?_, ?_⟩
      · rw [hfuel, hdir, geometricSubtree_snoc, hlarge, Option.bind_some]
        simp only [hlarge', Option.map_some, Nat.add_sub_of_le hL]
      · rw [hfuel, hdir, geometricSubtree_snoc, hsmall, Option.bind_some]
        simp only [hsmall', Option.map_some, Nat.add_sub_of_le hS]

end PairedState

end OnlineListLabeling.Counterexample

/- Counterexamples/ThresholdSteps.lean -/
namespace OnlineListLabeling.Counterexample

noncomputable abbrev counterexampleTheta : ℝ := 1 / 4

noncomputable def nominal (N level : ℕ) : ℝ := (N : ℝ) / 2 ^ level

noncomputable def densityError (N : ℕ) (s : Subproblem) : ℝ :=
  4 * ((s.count : ℝ) / nominal N s.level - 1)

noncomputable def densityJump (N : ℕ) (s : Subproblem) (k : ℕ) : ℝ :=
  (8 * ((k : ℝ) - (s.count : ℝ) / 2)) / nominal N s.level

theorem nominal_pos {N : ℕ} (hN : 0 < N) (level : ℕ) : 0 < nominal N level := by
  unfold nominal
  positivity

theorem nominal_succ (N level : ℕ) : nominal N (level + 1) = nominal N level / 2 := by
  simp only [nominal, pow_succ, div_div]

theorem count_eq_of_densityError {N : ℕ} (hN : 0 < N) (s : Subproblem) :
    (s.count : ℝ) = nominal N s.level * (1 + densityError N s / 4) := by
  unfold densityError
  field_simp [(nominal_pos hN s.level).ne']
  ring

theorem densityError_child {N : ℕ} (hN : 0 < N) (s : Subproblem) (k : ℕ) (hk : k ≤ s.count) :
    densityError N (leftSubproblem s k) = densityError N s + densityJump N s k ∧
      densityError N (rightSubproblem s k) = densityError N s - densityJump N s k := by
  have hU := (nominal_pos hN s.level).ne'
  simp only [densityError, densityJump, leftSubproblem, rightSubproblem, nominal_succ, Nat.cast_sub hk]
  constructor <;> field_simp [hU] <;> ring

theorem radius_eq_densityError (N : ℕ) (s : Subproblem) :
    radius N counterexampleTheta s = nominal N s.level * (1 / 2 - |densityError N s|) /
      (4 * Real.sqrt (logCost N)) := by
  unfold radius Subproblem.slack margin Subproblem.density densityError counterexampleTheta nominal
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [← div_div]
  congr 1
  ring

theorem radius_close_of_central {n : ℕ} {r : Fin (n + 1)} {large small : Subproblem}
    (e : ErasedInterval r large small) (hN : 8 ≤ n + 1) (hx : |densityError (n + 1) large| ≤ 1 / 8) :
    |radius (n + 1) counterexampleTheta large - radius n counterexampleTheta small| ≤
      4 / Real.sqrt (logCost (n + 1)) := by
  have hU := nominal_pos (show 0 < n + 1 by omega) large.level
  have ha := count_eq_of_densityError (show 0 < n + 1 by omega) large
  have hb : |(large.count : ℝ) - nominal (n + 1) large.level| ≤
      nominal (n + 1) large.level * counterexampleTheta / 2 := by
    nth_rw 1 [ha]
    rw [show nominal (n + 1) large.level * (1 + densityError (n + 1) large / 4) -
      nominal (n + 1) large.level = nominal (n + 1) large.level * (densityError (n + 1) large / 4) by ring,
      abs_mul, abs_of_pos hU, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hU.le
    dsimp [counterexampleTheta]
    linarith
  simpa only [Nat.add_sub_cancel, radius, nominal] using
    candidateRadiiCloseAfterDeletion (n + 1) hN large small e.level counterexampleTheta
      (by norm_num [counterexampleTheta]) (by norm_num [counterexampleTheta]) e.counts_close hb

private theorem candidateCount_bounds {N : ℕ} {θ : ℝ} {s : Subproblem}
    (hR : 0 ≤ radius N θ s) (hl : 0 ≤ (s.count : ℝ) / 2 - 1 - radius N θ s)
    (hu : (s.count : ℝ) / 2 - 1 + radius N θ s < s.count) :
    2 * radius N θ s - 1 ≤ ((s.candidates N θ).length : ℝ) ∧
      ((s.candidates N θ).length : ℝ) ≤ 2 * radius N θ s + 1 := by
  classical
  let lower := (s.count : ℝ) / 2 - 1 - radius N θ s
  let upper := (s.count : ℝ) / 2 - 1 + radius N θ s
  have hset : (s.candidates N θ).toFinset =
      (Finset.range s.count).filter (fun j : ℕ => lower ≤ (j : ℝ) ∧ (j : ℝ) ≤ upper) := by
    ext j
    simp only [List.mem_toFinset, mem_candidates, Finset.mem_filter, Finset.mem_range]
    dsimp [lower, upper]
    constructor <;> rintro ⟨hj, hlow, hhigh⟩ <;> exact ⟨hj, by linarith, by linarith⟩
  have hnodup : (s.candidates N θ).Nodup := (List.nodup_range).filter _
  have hcard := integerWindow_card s.count lower upper hl (by dsimp [lower, upper]; linarith) hu
  dsimp only at hcard
  rw [← hset, List.toFinset_card_of_nodup hnodup] at hcard
  dsimp [lower, upper] at hcard
  exact ⟨by linarith [hcard.1], by linarith [hcard.2]⟩

namespace PairedState

variable {n : ℕ} {r : Fin (n + 1)}

noncomputable def largeWindow (s : PairedState r) : Finset (Fin (n + 1)) :=
  nativeWindow (n + 1) counterexampleTheta s.large s.aligned.bound

noncomputable def smallWindow (s : PairedState r) : Finset (Fin (n + 1)) :=
  erasedWindow s.aligned counterexampleTheta

noncomputable def unionWindow (s : PairedState r) : Finset (Fin (n + 1)) :=
  s.largeWindow ∪ s.smallWindow

structure CentralWindows (s : PairedState r) (S : ℝ) (d : ℕ) : Prop where
  largeRadiusLo : (3 / 2 : ℝ) * 2 ^ d ≤ radius (n + 1) counterexampleTheta s.large
  largeRadiusHi : radius (n + 1) counterexampleTheta s.large ≤ 2 * (2 : ℝ) ^ d
  close : |radius (n + 1) counterexampleTheta s.large - radius n counterexampleTheta s.small| ≤ 4 / S
  branch : 4 < (s.large.candidates (n + 1) counterexampleTheta).length ∧
    4 < (s.small.candidates n counterexampleTheta).length
  unionLo : radius (n + 1) counterexampleTheta s.large ≤ (s.unionWindow.card : ℝ)
  unionHi : (s.unionWindow.card : ℝ) ≤ 5 * radius (n + 1) counterexampleTheta s.large
  rangeLarge : 0 ≤ (s.large.count : ℝ) / 2 - 1 - radius (n + 1) counterexampleTheta s.large ∧
    (s.large.count : ℝ) / 2 - 1 + radius (n + 1) counterexampleTheta s.large < s.large.count

theorem centralWindows (s : PairedState r) (S : ℝ) (d : ℕ) (hN : 8 ≤ n + 1)
    (hS : 64 ≤ S) (hSqrt : Real.sqrt (logCost (n + 1)) = S) (hd : 1 ≤ d)
    (hU : nominal (n + 1) s.large.level = 16 * S * (2 : ℝ) ^ d)
    (hx : |densityError (n + 1) s.large| ≤ 1 / 8) : s.CentralWindows S d := by
  let U := nominal (n + 1) s.large.level
  let R := radius (n + 1) counterexampleTheta s.large
  let R' := radius n counterexampleTheta s.small
  have hSpos : 0 < S := by linarith
  have hpow2 : (2 : ℝ) ≤ 2 ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
  have hUbig : 64 ≤ U := by
    change _ = _ at hU
    dsimp only [U]; rw [hU]
    nlinarith [mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hpow2)]
  have he : R = 4 * (2 : ℝ) ^ d * (1 / 2 - |densityError (n + 1) s.large|) := by
    dsimp only [R]; rw [radius_eq_densityError, hU, hSqrt]
    field_simp
    ring
  have hRlo : (3 / 2 : ℝ) * 2 ^ d ≤ R := by
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show (0 : ℝ) ≤ 2 ^ d by positivity)]
  have hRhi : R ≤ 2 * (2 : ℝ) ^ d := by
    rw [he]
    nlinarith [mul_nonneg (abs_nonneg (densityError (n + 1) s.large)) (show (0 : ℝ) ≤ 2 ^ d by positivity)]
  have hsmall : 4 / S ≤ 1 / 16 := (div_le_iff₀ hSpos).2 (by nlinarith)
  have hclose : |R - R'| ≤ 4 / S := by
    simpa only [hSqrt] using radius_close_of_central s.aligned hN hx
  have hck := abs_le.mp (hclose.trans hsmall)
  have hR3 : 3 ≤ R := by linarith
  have hwidth : R ≤ U / 16 := by
    change R ≤ nominal (n + 1) s.large.level / 16
    rw [hU]
    nlinarith [mul_nonneg (sub_nonneg.mpr hS) (show (0 : ℝ) ≤ 2 ^ d by positivity)]
  have ha : U / 2 ≤ (s.large.count : ℝ) := by
    rw [count_eq_of_densityError (by omega : 0 < n + 1)]
    change U / 2 ≤ U * (1 + densityError (n + 1) s.large / 4)
    nlinarith [mul_nonneg (show 0 ≤ U by linarith) (show 0 ≤ densityError (n + 1) s.large + 1 / 8 by linarith [(abs_le.mp hx).1])]
  have ha' : U / 2 - 1 ≤ (s.small.count : ℝ) := by linarith [(abs_le.mp s.aligned.counts_close).2]
  have hL := candidateCount_bounds (s := s.large) (N := n + 1) (θ := counterexampleTheta)
    (by change 0 ≤ R; linarith) (by change 0 ≤ (s.large.count : ℝ) / 2 - 1 - R; linarith)
    (by change (s.large.count : ℝ) / 2 - 1 + R < s.large.count; linarith)
  have hS' := candidateCount_bounds (s := s.small) (N := n) (θ := counterexampleTheta)
    (by change 0 ≤ R'; linarith) (by change 0 ≤ (s.small.count : ℝ) / 2 - 1 - R'; linarith)
    (by change (s.small.count : ℝ) / 2 - 1 + R' < s.small.count; linarith)
  change 2 * R - 1 ≤ _ ∧ _ ≤ 2 * R + 1 at hL
  change 2 * R' - 1 ≤ _ ∧ _ ≤ 2 * R' + 1 at hS'
  have hcardL : s.largeWindow.card = (s.large.candidates (n + 1) counterexampleTheta).length := nativeWindow_card ..
  have hcardS : s.smallWindow.card = (s.small.candidates n counterexampleTheta).length := erasedWindow_card ..
  have hlo : (s.largeWindow.card : ℝ) ≤ s.unionWindow.card := by
    exact_mod_cast Finset.card_le_card (Finset.subset_union_left : s.largeWindow ⊆ s.unionWindow)
  have hhi : (s.unionWindow.card : ℝ) ≤ (s.largeWindow.card : ℝ) + s.smallWindow.card := by
    exact_mod_cast Finset.card_union_le s.largeWindow s.smallWindow
  rw [hcardL] at hlo
  rw [hcardL, hcardS] at hhi
  refine ⟨hRlo, hRhi, hclose, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
  · exact_mod_cast (show (4 : ℝ) < (s.large.candidates (n + 1) counterexampleTheta).length by linarith [hL.1])
  · exact_mod_cast (show (4 : ℝ) < (s.small.candidates n counterexampleTheta).length by linarith [hS'.1])
  · change R ≤ _; linarith [hL.1]
  · change _ ≤ 5 * R; linarith [hL.2, hS'.2]
  · change 0 ≤ (s.large.count : ℝ) / 2 - 1 - R; linarith
  · change (s.large.count : ℝ) / 2 - 1 + R < s.large.count; linarith

theorem unionWindow_nonempty (s : PairedState r) {S : ℝ} {d : ℕ} (h : s.CentralWindows S d) :
    s.unionWindow.Nonempty :=
  (s.windowsNonempty counterexampleTheta h.branch).1.mono Finset.subset_union_left

theorem commonWindow_ratio (s : PairedState r) {S : ℝ} {d : ℕ}
    (h : s.CentralWindows S d) (hS : 64 ≤ S) (hd : 4 ≤ d) :
    (1 / 2 : ℝ) ≤ ((s.largeWindow ∩ s.smallWindow).card : ℝ) / s.unionWindow.card := by
  have hclose : |radius (n + 1) counterexampleTheta s.large - radius n counterexampleTheta s.small| ≤ 1 / 2 :=
    h.close.trans ((div_le_iff₀ (by linarith : 0 < S)).2 (by linarith))
  have hbad := pairedWindowDisagreement_card s.aligned counterexampleTheta hclose
  change (s.unionWindow \ (s.largeWindow ∩ s.smallWindow)).card ≤ 11 at hbad
  have hsub : s.largeWindow ∩ s.smallWindow ⊆ s.unionWindow := Finset.inter_subset_union
  rw [Finset.card_sdiff_of_subset hsub] at hbad
  have hb : (s.unionWindow.card : ℝ) ≤ (s.largeWindow ∩ s.smallWindow).card + 11 := by
    exact_mod_cast (show s.unionWindow.card ≤ (s.largeWindow ∩ s.smallWindow).card + 11 by omega)
  have hU : (24 : ℝ) ≤ s.unionWindow.card := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    norm_num at hpow
    linarith [h.unionLo, h.largeRadiusLo]
  apply (le_div_iff₀ (by linarith : 0 < (s.unionWindow.card : ℝ))).2
  linarith

def leftCount (s : PairedState r) (j : Fin (n + 1)) : ℕ := j.val - s.large.firstRank + 1

theorem local_candidate (s : PairedState r) {j : Fin (n + 1)} (hj : j ∈ s.largeWindow) :
    s.leftCount j ≤ s.large.count ∧
      |(s.leftCount j : ℝ) - (s.large.count : ℝ) / 2| ≤ radius (n + 1) counterexampleTheta s.large := by
  obtain ⟨k, hmem, hj⟩ := (mem_nativeWindow j).1 hj
  obtain ⟨hk, hlo, hhi⟩ := mem_candidates.mp hmem
  have hk' : s.leftCount j = k + 1 := by simp [leftCount, hj]
  rw [hk']
  push_cast
  exact ⟨by omega, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem jump_bound (s : PairedState r) (S : ℝ) (hN : 8 ≤ n + 1) (hS : 0 < S)
    (hSqrt : Real.sqrt (logCost (n + 1)) = S) {j : Fin (n + 1)} (hj : j ∈ s.largeWindow) :
    |densityJump (n + 1) s.large (s.leftCount j)| ≤ 1 / S := by
  have hU := nominal_pos (show 0 < n + 1 by omega) s.large.level
  have hR := (s.local_candidate hj).2
  rw [radius_eq_densityError, hSqrt] at hR
  rw [densityJump, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hU]
  apply (div_le_iff₀ hU).2
  rw [div_mul_eq_mul_div]
  have h := (le_div_iff₀ (show 0 < 4 * S by positivity)).1 hR
  apply (le_div_iff₀ hS).2
  nlinarith [mul_nonneg hU.le (abs_nonneg (densityError (n + 1) s.large))]

def InRegion (k : ℕ) (s : PairedState r) : Prop :=
  r.val < s.large.firstRank ∧ s.large.firstRank + s.large.count ≤ k ∧ r.val ≤ s.large.firstSlot

def ChildLarge (s t : PairedState r) (k : ℕ) (dir : Bool) : Prop :=
  t.large = if dir then rightSubproblem s.large k else leftSubproblem s.large k

theorem child_inRegion {s t : PairedState r} {k a : ℕ} {dir : Bool} (hc : s.ChildLarge t a dir)
    (ha : a ≤ s.large.count) (h : s.InRegion k) : t.InRegion k := by
  unfold ChildLarge at hc
  unfold InRegion at h ⊢
  cases dir <;> simp [hc, leftSubproblem, rightSubproblem] <;> omega

noncomputable def Geometry (S d : ℕ) (s : PairedState r) : Prop :=
  nominal (n + 1) s.large.level = 16 * (S : ℝ) * (2 : ℝ) ^ d ∧
  s.large.width = 24 * S * (2 : ℕ) ^ d

theorem child_geometry {s t : PairedState r} {S d a : ℕ} {dir : Bool}
    (hc : s.ChildLarge t a dir) (h : s.Geometry S (d + 1)) : t.Geometry S d := by
  have hW : s.large.width = (24 * S * 2 ^ d) * 2 := by rw [h.2, Nat.pow_succ]; ring
  have hhalf : s.large.width / 2 = 24 * S * 2 ^ d := by rw [hW]; omega
  have hrem : s.large.width - s.large.width / 2 = 24 * S * 2 ^ d := by omega
  have hU : nominal (n + 1) (s.large.level + 1) = 16 * (S : ℝ) * (2 : ℝ) ^ d := by
    rw [nominal_succ, h.1, pow_succ]
    ring
  unfold ChildLarge at hc
  unfold Geometry
  cases dir
  · simp only [hc, Bool.false_eq_true, if_false, leftSubproblem]
    exact ⟨hU, hhalf⟩
  · simp only [hc, if_true, rightSubproblem]
    exact ⟨hU, hrem⟩

noncomputable def after (s : PairedState r) (a : Sample n) (f : PairedState r → ℝ) : ℝ :=
  (s.step counterexampleTheta a.1 a.2).elim 0 f

/-- The prescribed direction may depend on which common candidate is selected. -/
theorem mean_after_ge_selected (s : PairedState r) {S : ℝ} {d : ℕ} (h : s.CentralWindows S d)
    (T : Finset (Fin (n + 1))) (hT : T ⊆ s.largeWindow ∩ s.smallWindow)
    (direction : Fin (n + 1) → Bool) (f : PairedState r → ℝ) (hf : ∀ t, 0 ≤ f t)
    (a : ℝ)
    (hm : ∀ j ∈ T, ∀ t : PairedState r, s.ChildLarge t (s.leftCount j) (direction j) → a ≤ f t) :
    a * (((T.card : ℝ) / s.unionWindow.card) / 2) ≤ mean (fun z : Sample n => s.after z f) := by
  classical
  let hU := s.unionWindow_nonempty h
  let selected := fun π : Equiv.Perm (Fin (n + 1)) => pivot s.unionWindow hU π ∈ T
  have hsub : T ⊆ s.unionWindow := hT.trans Finset.inter_subset_union
  have hmean := meanPivotMem s.unionWindow hU T hsub
  have hzero (z : Sample n) : 0 ≤ s.after z f := by unfold after; cases s.step _ _ _ <;> simp [hf]
  rw [mean_prod]
  calc
    _ = mean (fun π => (a / 2) * (if selected π then 1 else 0)) := by
      rw [mean_mul_left, hmean]
      ring
    _ ≤ _ := mean_mono (fun π => by
      rw [mean_bool]
      by_cases hsel : selected π
      · let j := pivot s.unionWindow hU π
        have hj : j ∈ T := hsel
        obtain ⟨t, ht, hc⟩ := s.step_of_union_min counterexampleTheta π (direction j) h.branch hU (hT hj)
        have hf' : a ≤ s.after (π, direction j) f := by
          unfold after
          rw [ht]
          exact hm j hj t hc
        simp only [if_pos hsel, mul_one]
        cases hdir : direction j
        · rw [hdir] at hf'
          linarith [hzero (π, true)]
        · rw [hdir] at hf'
          linarith [hzero (π, false)]
      · simp only [if_neg hsel, mul_zero]
        linarith [hzero (π, false), hzero (π, true)])

theorem local_mem_common (s : PairedState r) (hq : r.val < s.large.firstRank)
    {u : ℕ} (hu : u < s.large.count)
    (hL : |(u : ℝ) + 1 - (s.large.count : ℝ) / 2| ≤ radius (n + 1) counterexampleTheta s.large)
    (hS : |(u : ℝ) + 1 - (s.large.count : ℝ) / 2| ≤ radius n counterexampleTheta s.small) :
    ∃ j ∈ s.largeWindow ∩ s.smallWindow, j.val = s.large.firstRank + u ∧ s.leftCount j = u + 1 := by
  let j : Fin (n + 1) := ⟨s.large.firstRank + u, by have := s.aligned.bound; omega⟩
  have hJ : r.val < j.val := by dsimp [j]; omega
  have hcount := s.aligned.notContaining_count (Or.inl hq)
  have hstart : s.small.firstRank = s.large.firstRank - 1 := by rw [s.aligned.start, eraseBoundary, if_pos hq]
  refine ⟨j, Finset.mem_inter.mpr ⟨(mem_nativeWindow j).2 ⟨u, ?_, rfl⟩, ?_⟩, rfl, ?_⟩
  · rw [mem_candidates]
    exact ⟨hu, by linarith [(abs_le.mp hL).1], by linarith [(abs_le.mp hL).2]⟩
  · apply (mem_erasedWindow s.aligned counterexampleTheta j).2
    refine ⟨fun he => (Nat.ne_of_gt hJ) (congrArg Fin.val he), u, ?_, ?_⟩
    · rw [mem_candidates, hcount]
      exact ⟨hu, by linarith [(abs_le.mp hS).1], by linarith [(abs_le.mp hS).2]⟩
    · rw [eraseBoundary, if_pos hJ, hstart]
      dsimp [j]
      omega
  · simp [j, leftCount]

/-- A middle strip of the upper half of the window supplies an inward step of controlled size. -/
theorem steeringWindow (s : PairedState r) (S : ℝ) (d : ℕ) (hN : 8 ≤ n + 1) (hS : 64 ≤ S)
    (hSqrt : Real.sqrt (logCost (n + 1)) = S) (hd : 2 ≤ d)
    (hU : nominal (n + 1) s.large.level = 16 * S * (2 : ℝ) ^ d)
    (hx : |densityError (n + 1) s.large| ≤ 1 / 8) (hq : r.val < s.large.firstRank) :
    ∃ T : Finset (Fin (n + 1)), T ⊆ s.largeWindow ∩ s.smallWindow ∧
      (1 / 60 : ℝ) ≤ (T.card : ℝ) / s.unionWindow.card ∧
      ∀ j ∈ T, 3 / (8 * S) ≤ densityJump (n + 1) s.large (s.leftCount j) ∧
        densityJump (n + 1) s.large (s.leftCount j) ≤ 3 / (4 * S) := by
  classical
  let R := radius (n + 1) counterexampleTheta s.large
  let R' := radius n counterexampleTheta s.small
  let c : ℝ := (s.large.count : ℝ) / 2 - 1
  let h := s.centralWindows S d hN hS hSqrt (by omega) hU hx
  have hbig : 6 ≤ R := by
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    norm_num at hp
    linarith [h.largeRadiusLo]
  have hclose : |R - R'| ≤ 1 / 16 := h.close.trans ((div_le_iff₀ (by linarith : 0 < S)).2 (by linarith))
  let Q := (Finset.range s.large.count).filter (fun u : ℕ => c + R / 2 ≤ (u : ℝ) ∧ (u : ℝ) ≤ c + 3 * R / 4)
  let e : Q ↪ Fin (n + 1) := ⟨fun u => ⟨s.large.firstRank + u.val, by
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp u.property).1
    have h2 := s.aligned.bound
    omega⟩, fun u v he => Subtype.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  let T := Q.attach.map e
  have hcLo : 0 ≤ c - R := h.rangeLarge.1
  have hcHi : c + R < (s.large.count : ℝ) := h.rangeLarge.2
  have hcard := (integerWindow_card s.large.count (c + R / 2) (c + 3 * R / 4)
    (by linarith) (by linarith) (by linarith)).1
  change c + 3 * R / 4 - (c + R / 2) - 1 ≤ (Q.card : ℝ) at hcard
  have hTcard : T.card = Q.card := by simp [T]
  have huCard : 0 < (s.unionWindow.card : ℝ) := by linarith [h.unionLo]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨hu, hlo, hhi⟩ := Finset.mem_filter.mp u.property
    obtain ⟨j, hj, he, _⟩ := s.local_mem_common hq (Finset.mem_range.mp hu)
      (abs_le.mpr ⟨by dsimp [c] at *; linarith, by dsimp [c] at *; linarith⟩)
      (abs_le.mpr ⟨by dsimp [c] at *; linarith [(abs_le.mp hclose).2],
        by dsimp [c] at *; linarith [(abs_le.mp hclose).2]⟩)
    have he' : e u = j := Fin.ext he.symm
    simpa only [he'] using hj
  · apply (le_div_iff₀ huCard).2
    rw [hTcard]
    linarith [h.unionHi]
  · intro j hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp u.property
    have hk : s.leftCount (e u) = u.val + 1 := by
      change s.large.firstRank + u.val - s.large.firstRank + 1 = u.val + 1
      omega
    rw [densityJump, hk, Nat.cast_add, Nat.cast_one, hU]
    have hpos : 0 < 16 * S * (2 : ℝ) ^ d := by positivity
    constructor
    · apply (le_div_iff₀ hpos).2
      rw [show 3 / (8 * S) * (16 * S * (2 : ℝ) ^ d) = 6 * (2 : ℝ) ^ d by field_simp; ring]
      dsimp [c] at hlo
      linarith [h.largeRadiusLo]
    · apply (div_le_iff₀ hpos).2
      rw [show 3 / (4 * S) * (16 * S * (2 : ℝ) ^ d) = 12 * (2 : ℝ) ^ d by field_simp; ring]
      dsimp [c] at hhi
      linarith [h.largeRadiusHi]

end PairedState

end OnlineListLabeling.Counterexample

/- Counterexamples/ThresholdPhases.lean -/
namespace OnlineListLabeling.Counterexample

theorem centralPotential_nonneg (x : ℝ) : 0 ≤ counterexampleCentralPotential x := by
  unfold counterexampleCentralPotential
  split
  · rename_i hx
    have h := abs_le.mp hx
    have hp := mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ 4 * Real.pi)
    have hn := mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ 4 * Real.pi)
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  · rfl

theorem centralPotential_le_one (x : ℝ) : counterexampleCentralPotential x ≤ 1 := by
  unfold counterexampleCentralPotential
  split
  · exact Real.cos_le_one _
  · norm_num

theorem centralPotential_half {x : ℝ} (hx : |x| ≤ 1 / 16) : 1 / 2 ≤ counterexampleCentralPotential x := by
  rw [counterexampleCentralPotential, if_pos (hx.trans (by norm_num))]
  have hangle : |4 * Real.pi * x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi)]
    have h := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4 * Real.pi)
    linarith [Real.pi_lt_four]
  have hsquare : (4 * Real.pi * x) ^ 2 ≤ 1 ^ 2 := (sq_le_sq).2 (by simpa using hangle)
  linarith [Real.one_sub_sq_div_two_le_cos (x := 4 * Real.pi * x)]

noncomputable def indicator {α : Type*} (P : α → Prop) (x : α) : ℝ := by
  classical
  exact if P x then 1 else 0

theorem indicator_nonneg {α : Type*} (P : α → Prop) (x : α) : 0 ≤ indicator P x := by
  classical
  by_cases h : P x <;> simp [indicator, h]

namespace PairedState

variable {n : ℕ} {r : Fin (n + 1)}

theorem after_nonneg (s : PairedState r) (a : Sample n) (f : PairedState r → ℝ)
    (hf : ∀ t, 0 ≤ f t) : 0 ≤ s.after a f := by
  unfold after
  cases s.step _ _ _ <;> simp [hf]

noncomputable def centralWeight (S d k : ℕ) (s : PairedState r) : ℝ := by
  classical
  exact if s.Geometry S d ∧ s.InRegion k then counterexampleCentralPotential (densityError (n + 1) s.large) else 0

theorem centralWeight_nonneg (S d k : ℕ) (s : PairedState r) : 0 ≤ s.centralWeight S d k := by
  unfold centralWeight
  split
  · exact centralPotential_nonneg _
  · rfl

theorem centralWeight_le_indicator (S d k : ℕ) (s : PairedState r) :
    s.centralWeight S d k ≤ indicator (fun t => t.Geometry S d ∧ t.InRegion k ∧
      |densityError (n + 1) t.large| ≤ 1 / 8) s := by
  classical
  unfold centralWeight indicator
  split
  · rename_i hg
    by_cases hx : |densityError (n + 1) s.large| ≤ 1 / 8
    · rw [if_pos ⟨hg.1, hg.2, hx⟩]
      exact centralPotential_le_one _
    · rw [if_neg (fun h => hx h.2.2), counterexampleCentralPotential, if_neg hx]
  · split <;> norm_num

theorem mean_centralWeight_step (s : PairedState r) (S d k : ℕ) (hN : 8 ≤ n + 1) (hS : 64 ≤ S)
    (hSqrt : Real.sqrt (logCost (n + 1)) = S) :
    (1 - (8 * Real.pi ^ 2) / (S : ℝ) ^ 2) * s.centralWeight S (d + 1) k -
      11 / (2 : ℝ) ^ (d + 1) ≤ mean (fun z : Sample n => s.after z (centralWeight S d k)) := by
  classical
  have hS' : (64 : ℝ) ≤ S := by exact_mod_cast hS
  have hr : ∀ z : Sample n, 0 ≤ s.after z (centralWeight S d k) :=
    fun z => s.after_nonneg z _ (centralWeight_nonneg S d k)
  have hrmean : 0 ≤ mean (fun z : Sample n => s.after z (centralWeight S d k)) := by
    unfold mean
    exact div_nonneg (Finset.sum_nonneg fun z _ => hr z) (by positivity)
  by_cases hg : s.Geometry S (d + 1) ∧ s.InRegion k
  · by_cases hx : |densityError (n + 1) s.large| ≤ 1 / 8
    · let x := densityError (n + 1) s.large
      let h := s.centralWindows (S : ℝ) (d + 1) hN hS' hSqrt (by omega) hg.1.1 hx
      let hL := (s.windowsNonempty counterexampleTheta h.branch).1
      let hU := (s.windowsNonempty counterexampleTheta h.branch).2
      let jL := fun π : Equiv.Perm (Fin (n + 1)) => pivot s.largeWindow hL π
      let jU := fun π : Equiv.Perm (Fin (n + 1)) => pivot s.smallWindow hU π
      let jump := fun π => - densityJump (n + 1) s.large (s.leftCount (jL π))
      have hjump (π) : |jump π| ≤ 1 / (S : ℝ) := by
        dsimp only [jump]
        rw [abs_neg]
        exact s.jump_bound (S : ℝ) hN (by linarith) hSqrt (pivot_mem _ hL π)
      have hjump' (π) : |jump π| ≤ 1 / 8 := (hjump π).trans ((div_le_iff₀ (by linarith : 0 < (S : ℝ))).2 (by linarith))
      have hsq (π) : jump π ^ 2 ≤ 1 / (S : ℝ) ^ 2 := by
        have hsq' : jump π ^ 2 ≤ (1 / (S : ℝ)) ^ 2 := (sq_le_sq).2 (by
          simpa only [abs_of_nonneg (by positivity : 0 ≤ 1 / (S : ℝ))] using hjump π)
        simpa only [div_pow, one_pow] using hsq'
      have hstep := pairedPotentialStep s.largeWindow s.smallWindow hL hU x (1 / (S : ℝ) ^ 2)
        hx jump hjump' hsq
      have hclose : |radius (n + 1) counterexampleTheta s.large - radius n counterexampleTheta s.small| ≤ 1 / 2 :=
        h.close.trans ((div_le_iff₀ (by linarith : 0 < (S : ℝ))).2 (by linarith))
      have hbad := pairedWindowDisagreement_card s.aligned counterexampleTheta hclose
      have hden : (2 : ℝ) ^ (d + 1) ≤ (s.unionWindow.card : ℝ) := by
        linarith [h.unionLo, h.largeRadiusLo, show (0 : ℝ) ≤ 2 ^ (d + 1) by positivity]
      have hratio : (((s.largeWindow ∪ s.smallWindow) \ (s.largeWindow ∩ s.smallWindow)).card : ℝ) /
          s.unionWindow.card ≤ 11 / (2 : ℝ) ^ (d + 1) := by
        exact (div_le_div_of_nonneg_right (by exact_mod_cast hbad) (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
      have hmean : mean (fun π : Equiv.Perm (Fin (n + 1)) => mean (fun dir : Bool =>
          if jL π = jU π then counterexampleCentralPotential (if dir then x + jump π else x - jump π)
          else 0)) ≤ mean (fun z : Sample n => s.after z (centralWeight S d k)) := by
        rw [mean_prod]
        apply mean_mono
        intro π
        apply mean_mono
        intro dir
        by_cases he : jL π = jU π
        · obtain ⟨t, ht, ht'⟩ := s.step_of_agree counterexampleTheta π dir h.branch rfl he.symm
          have hj := s.local_candidate (pivot_mem _ hL π)
          have hgeom := child_geometry (show s.ChildLarge t (s.leftCount (jL π)) dir from ht') hg.1
          have hregion := child_inRegion (show s.ChildLarge t (s.leftCount (jL π)) dir from ht') hj.1 hg.2
          have herr := densityError_child (by omega : 0 < n + 1) s.large (s.leftCount (jL π)) hj.1
          rw [if_pos he, after, ht]
          change _ ≤ t.centralWeight S d k
          rw [centralWeight, if_pos (show t.Geometry S d ∧ t.InRegion k from ⟨hgeom, hregion⟩)]
          have heq : t.large = if dir then rightSubproblem s.large (s.leftCount (jL π))
              else leftSubproblem s.large (s.leftCount (jL π)) := ht'
          cases dir
          · simp only [Bool.false_eq_true, if_false] at heq ⊢
            rw [heq, herr.1]
            simp only [x, jump, sub_neg_eq_add, le_refl]
          · simp only [if_true] at heq ⊢
            rw [heq, herr.2]
            simp only [x, jump, sub_eq_add_neg, le_refl]
        · rw [if_neg he]
          exact hr (π, dir)
      rw [centralWeight, if_pos hg]
      exact (by
        apply le_trans _ (hstep.trans hmean)
        rw [div_eq_mul_inv (8 * Real.pi ^ 2)]
        rw [one_div]
        exact sub_le_sub_left hratio _)
    · rw [centralWeight, if_pos hg, counterexampleCentralPotential, if_neg hx, mul_zero, zero_sub]
      exact (neg_nonpos.mpr (by positivity)).trans hrmean
  · rw [centralWeight, if_neg hg, mul_zero, zero_sub]
    exact (neg_nonpos.mpr (by positivity)).trans hrmean

noncomputable def steerLimit (S j : ℕ) : ℝ :=
  max (3 / (4 * (S : ℝ))) (1 / 8 - (j : ℝ) * (3 / (8 * (S : ℝ))))

theorem steerLimit_le_central (S j : ℕ) (hS : 64 ≤ S) : steerLimit S j ≤ 1 / 8 := by
  have hS' : (64 : ℝ) ≤ S := by exact_mod_cast hS
  apply max_le
  · exact (div_le_iff₀ (by positivity)).2 (by linarith)
  · exact sub_le_self _ (by positivity)

theorem steerLimit_next (S j : ℕ) (hS : 0 < S) :
    max (3 / (4 * (S : ℝ))) (steerLimit S j - 3 / (8 * (S : ℝ))) ≤ steerLimit S (j + 1) := by
  unfold steerLimit
  apply max_le (le_max_left _ _)
  rw [← max_sub_sub_right]
  apply max_le
  · exact (sub_le_self _ (by positivity)).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    push_cast
    ring_nf
    rfl

def Steering (S d k j : ℕ) (s : PairedState r) : Prop :=
  s.Geometry S d ∧ s.InRegion k ∧ |densityError (n + 1) s.large| ≤ steerLimit S j

theorem mean_steering_step (s : PairedState r) (S d k ell : ℕ) (hN : 8 ≤ n + 1) (hS : 64 ≤ S)
    (hSqrt : Real.sqrt (logCost (n + 1)) = S) (hd : 1 ≤ d) :
    (1 / 128 : ℝ) * indicator (Steering S (d + 1) k ell) s ≤
      mean (fun z : Sample n => s.after z (indicator (Steering S d k (ell + 1)))) := by
  classical
  by_cases hs : s.Steering S (d + 1) k ell
  · have hS' : (64 : ℝ) ≤ S := by exact_mod_cast hS
    have hx := hs.2.2.trans (steerLimit_le_central S ell hS)
    let h := s.centralWindows (S : ℝ) (d + 1) hN hS' hSqrt (by omega) hs.1.1 hx
    obtain ⟨T, hT, hmass, hjump⟩ := s.steeringWindow (S : ℝ) (d + 1) hN hS' hSqrt
      (by omega) hs.1.1 hx hs.2.1.1
    let dir := decide (0 ≤ densityError (n + 1) s.large)
    have hstep := s.mean_after_ge_selected h T hT (fun _ => dir)
      (indicator (Steering S d k (ell + 1))) (indicator_nonneg _) 1
      (fun j hj t ht => by
        have hcounts := s.local_candidate (Finset.mem_inter.mp (hT hj)).1
        have hgeom := child_geometry ht hs.1
        have hregion := child_inRegion ht hcounts.1 hs.2.1
        have herr := densityError_child (by omega : 0 < n + 1) s.large (s.leftCount j) hcounts.1
        have hj := hjump j hj
        have hnew : |densityError (n + 1) t.large| ≤ steerLimit S (ell + 1) := by
          have hbound := stepTowardCenter (densityError (n + 1) s.large)
            (densityJump (n + 1) s.large (s.leftCount j)) _ _ hj.1 hj.2
          apply (le_trans _ (steerLimit_next S ell (by omega)))
          apply le_trans _ (max_le_max_left _ (sub_le_sub_right hs.2.2 _))
          refine le_trans ?_ hbound
          unfold ChildLarge at ht
          by_cases hsign : 0 ≤ densityError (n + 1) s.large
          · simp [dir, hsign, ht, herr.2]
          · simp [dir, hsign, ht, herr.1]
        rw [indicator, if_pos (show Steering S d k (ell + 1) t from ⟨hgeom, hregion, hnew⟩)])
    rw [indicator, if_pos hs, mul_one]
    exact (show (1 / 128 : ℝ) ≤ 1 * (((T.card : ℝ) / s.unionWindow.card) / 2) by linarith).trans hstep
  · rw [indicator, if_neg hs, mul_zero]
    unfold mean
    exact div_nonneg (Finset.sum_nonneg fun a _ => s.after_nonneg a _ (indicator_nonneg _)) (by positivity)

def Snapped (S k : ℕ) (s : PairedState r) : Prop :=
  s.Geometry S 0 ∧ s.InRegion k ∧ s.large.count = 16 * S

/-- One final shared midpoint pivot sets the count to its nominal value. -/
theorem mean_snap_step (s : PairedState r) (S k : ℕ) (hN : 8 ≤ n + 1) (hS : 64 ≤ S)
    (hSqrt : Real.sqrt (logCost (n + 1)) = S) (hs : s.Geometry S 1 ∧ s.InRegion k ∧
      |densityError (n + 1) s.large| ≤ 3 / (4 * (S : ℝ))) :
    (1 / 64 : ℝ) ≤ mean (fun z : Sample n => s.after z (indicator (Snapped S k))) := by
  classical
  have hS' : (64 : ℝ) ≤ S := by exact_mod_cast hS
  have hSpos : 0 < (S : ℝ) := by linarith
  have hx := hs.2.2
  have hx' : |densityError (n + 1) s.large| ≤ 1 / 8 :=
    hx.trans ((le_max_left _ _).trans (steerLimit_le_central S 0 hS))
  let h := s.centralWindows (S : ℝ) 1 hN hS' hSqrt le_rfl hs.1.1 hx'
  let a := 16 * S
  let R := radius (n + 1) counterexampleTheta s.large
  let R' := radius n counterexampleTheta s.small
  have hU : nominal (n + 1) s.large.level = 32 * (S : ℝ) := by
    rw [hs.1.1, pow_one]
    ring
  have hcount := count_eq_of_densityError (by omega : 0 < n + 1) s.large
  rw [hU] at hcount
  have ha : a ≤ s.large.count := by
    have hxlo := (abs_le.mp hx').1
    exact_mod_cast (show (a : ℝ) ≤ (s.large.count : ℝ) by
      simp only [a, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith [mul_nonneg hSpos.le (show 0 ≤ densityError (n + 1) s.large + 1 / 8 by linarith)])
  have ha0 : 0 < a := by dsimp [a]; omega
  have ha' : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one, sub_add_cancel]
  have hdist : |(a : ℝ) - (s.large.count : ℝ) / 2| ≤ 3 := by
    rw [show (a : ℝ) - (s.large.count : ℝ) / 2 = -(4 * (S : ℝ) * densityError (n + 1) s.large) by
      rw [hcount]; push_cast [a]; ring, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (S : ℝ))]
    calc
      _ ≤ 4 * (S : ℝ) * (3 / (4 * (S : ℝ))) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 3 := by field_simp
  have hR : R = 8 * (1 / 2 - |densityError (n + 1) s.large|) := by
    dsimp only [R]
    rw [radius_eq_densityError, hU, hSqrt]
    field_simp
    ring
  have hsmall : 4 / (S : ℝ) ≤ 1 / 16 := (div_le_iff₀ hSpos).2 (by linarith)
  have hsmall' : 3 / (4 * (S : ℝ)) ≤ 1 / 64 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hclose := (abs_le.mp (h.close.trans hsmall)).2
  change R - R' ≤ 1 / 16 at hclose
  have hbL : 3 ≤ R := by linarith [hx.trans hsmall']
  have hbS : 3 ≤ R' := by linarith [hx.trans hsmall']
  obtain ⟨j, hj, _, hjcount⟩ := s.local_mem_common hs.2.1.1 (by omega : a - 1 < s.large.count)
    (by rw [ha']; exact hdist.trans hbL) (by rw [ha']; exact hdist.trans hbS)
  have hjk : s.leftCount j = a := hjcount.trans (Nat.sub_add_cancel (by omega))
  have hmass : (1 / 20 : ℝ) ≤ (({j} : Finset (Fin (n + 1))).card : ℝ) / s.unionWindow.card := by
    have hpos : 0 < (s.unionWindow.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (s.unionWindow_nonempty h)
    have hu := h.unionHi
    have hRhi := h.largeRadiusHi
    norm_num at hRhi
    apply (le_div_iff₀ hpos).2
    simp only [Finset.card_singleton, Nat.cast_one]
    linarith
  have hstep := s.mean_after_ge_selected h {j} (Finset.singleton_subset_iff.mpr hj) (fun _ => false)
    (indicator (Snapped S k)) (indicator_nonneg _) 1 (fun u hu t ht => by
      have huj := Finset.mem_singleton.mp hu
      subst u
      have hgeom := child_geometry ht hs.1
      have hregion := child_inRegion ht (hjk.trans_le ha) hs.2.1
      have htc : t.large.count = 16 * S := by
        unfold ChildLarge at ht
        rw [if_neg Bool.false_ne_true] at ht
        rw [ht]
        exact hjk
      rw [indicator, if_pos (show Snapped S k t from ⟨hgeom, hregion, htc⟩)])
  exact (show (1 / 64 : ℝ) ≤ 1 * (((({j} : Finset (Fin (n + 1))).card : ℝ) / s.unionWindow.card) / 2) by
    linarith).trans hstep

end PairedState

end OnlineListLabeling.Counterexample

/- Counterexamples/ThresholdSurvival.lean -/
namespace OnlineListLabeling.Counterexample
namespace PairedState

variable {n : ℕ} {r : Fin (n + 1)}

noncomputable def averageAt (r : Fin (n + 1)) (M depth : ℕ) (f : PairedState r → ℝ) : ℝ :=
  mean (fun p : Fin depth → Sample n => (trace r M counterexampleTheta depth p).elim 0 f)

theorem averageAt_mono (r : Fin (n + 1)) (M depth : ℕ) {f g : PairedState r → ℝ}
    (h : ∀ s, f s ≤ g s) : averageAt r M depth f ≤ averageAt r M depth g := by
  unfold averageAt
  apply mean_mono
  intro p
  cases trace r M counterexampleTheta depth p <;> simp [h]

theorem averageAt_step (r : Fin (n + 1)) (M depth : ℕ) (f g : PairedState r → ℝ)
    (rate loss : ℝ) (hloss : 0 ≤ loss)
    (h : ∀ s, rate * f s - loss ≤ mean (fun z : Sample n => s.after z g)) :
    rate * averageAt r M depth f - loss ≤ averageAt r M (depth + 1) g := by
  rw [averageAt, averageAt, mean_snoc, ← mean_affine]
  apply mean_mono
  intro p
  have hh := fun z : Sample n => trace_snoc r M counterexampleTheta depth p z
  simp only [hh]
  cases ht : trace r M counterexampleTheta depth p
  · simp [mean, hloss]
  · simpa only [Option.elim_some, Option.bind_some, after] using h _

private theorem series_lower (E loss : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hloss : ∀ j, 0 ≤ loss j) (steps : ℕ)
    (hstep : ∀ j < steps, c * E j - loss j ≤ E (j + 1)) :
    c ^ steps * E 0 - (∑ j ∈ Finset.range steps, loss j) ≤ E steps := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    have h1 := mul_le_mul_of_nonneg_left (ih (fun j hj => hstep j (by omega))) hc
    have hsum : 0 ≤ ∑ j ∈ Finset.range steps, loss j := Finset.sum_nonneg fun j _ => hloss j
    have h2 := mul_le_mul_of_nonneg_right hc' hsum
    rw [pow_succ, Finset.sum_range_succ]
    linarith only [h1, h2, hstep steps (by omega)]

/-- The central potential survives for at most `S²` levels with a constant multiplicative
loss and the sum of the geometrically decreasing disagreement probabilities. -/
theorem central_survival (r : Fin (n + 1)) (M base steps gap S k : ℕ) (hN : 8 ≤ n + 1)
    (hS : 64 ≤ S) (hSqrt : Real.sqrt (logCost (n + 1)) = S) (hsteps : steps ≤ S ^ 2) :
    Real.exp (-(2 * (8 * Real.pi ^ 2))) * averageAt r M base (centralWeight S (gap + steps) k) -
      11 / (2 : ℝ) ^ gap ≤ averageAt r M (base + steps) (centralWeight S gap k) := by
  let B : ℝ := 8 * Real.pi ^ 2
  let c := 1 - B / (S : ℝ) ^ 2
  have hS' : (64 : ℝ) ≤ S := by exact_mod_cast hS
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hhalf : B / (S : ℝ) ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    dsimp [B]
    nlinarith [sq_nonneg ((S : ℝ) - 64), Real.pi_pos, Real.pi_lt_four,
      mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) Real.pi_pos.le]
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hc' : c ≤ 1 := sub_le_self _ (div_nonneg hB (by positivity))
  have hpow : Real.exp (-(2 * B)) ≤ c ^ steps := by
    have hs : 0 < S ^ 2 := by positivity
    have h := counterexamplePotentialPower B (S ^ 2) hB hs (by simpa only [Nat.cast_pow] using hhalf)
    exact (by simpa only [Nat.cast_pow, c, neg_mul] using h : Real.exp (-(2 * B)) ≤ c ^ (S ^ 2)).trans
      (pow_le_pow_of_le_one hc hc' hsteps)
  let E := fun j => averageAt r M (base + j) (centralWeight S (gap + (steps - j)) k)
  let L := fun j : ℕ => (11 : ℝ) / 2 ^ (gap + (steps - j))
  have hstep (j : ℕ) (hj : j < steps) : c * E j - L j ≤ E (j + 1) := by
    have he : gap + (steps - (j + 1)) + 1 = gap + (steps - j) := by omega
    have hn : base + j + 1 = base + (j + 1) := by omega
    have hh := averageAt_step r M (base + j) (centralWeight S (gap + (steps - (j + 1)) + 1) k)
      (centralWeight S (gap + (steps - (j + 1))) k) c (11 / (2 : ℝ) ^ (gap + (steps - (j + 1)) + 1))
      (by positivity) (fun s => s.mean_centralWeight_step S (gap + (steps - (j + 1))) k hN hS hSqrt)
    rw [he, hn] at hh
    exact hh
  have hsum := series_lower E L c hc hc' (by intro j; positivity) steps hstep
  have hE0 : 0 ≤ E 0 := by
    unfold E averageAt mean
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun p _ => by cases trace r M counterexampleTheta _ p <;> simp [centralWeight_nonneg]
  have hLoss := geometricLossSum_le 11 (by norm_num) gap steps
  have low := (sub_le_sub (mul_le_mul_of_nonneg_right hpow hE0) hLoss).trans hsum
  simpa only [E, Nat.add_zero, Nat.sub_zero, Nat.sub_self] using low

theorem steering_survival (r : Fin (n + 1)) (M base S k : ℕ) (hN : 8 ≤ n + 1)
    (hS : 64 ≤ S) (hSqrt : Real.sqrt (logCost (n + 1)) = S) :
    (1 / 128 : ℝ) ^ S * averageAt r M base (centralWeight S (S + 1) k) ≤
      averageAt r M (base + S) (indicator (Steering S 1 k S)) := by
  let E := fun j => averageAt r M (base + j) (indicator (Steering S (1 + (S - j)) k j))
  have hstep (j : ℕ) (hj : j < S) : (1 / 128 : ℝ) * E j - 0 ≤ E (j + 1) := by
    have hd : 1 + (S - (j + 1)) + 1 = 1 + (S - j) := by omega
    have he : base + j + 1 = base + (j + 1) := by omega
    have h := averageAt_step r M (base + j) (indicator (Steering S (1 + (S - (j + 1)) + 1) k j))
      (indicator (Steering S (1 + (S - (j + 1))) k (j + 1))) (1 / 128) 0 le_rfl
      (fun s => by
        simpa only [sub_zero] using (s.mean_steering_step S (1 + (S - (j + 1))) k j hN hS hSqrt (by omega)))
    rw [hd, he] at h
    exact h
  have hseries := series_lower E (fun _ => 0) (1 / 128) (by norm_num) (by norm_num) (fun _ => le_rfl) S hstep
  have hstart : averageAt r M base (centralWeight S (S + 1) k) ≤ E 0 := by
    simp only [E, Nat.add_zero, Nat.sub_zero, Nat.add_comm 1 S]
    apply averageAt_mono
    intro s
    have hlimit : steerLimit S 0 = 1 / 8 := by
      have hS' : (64 : ℝ) ≤ S := by exact_mod_cast hS
      simp only [steerLimit, Nat.cast_zero, zero_mul, sub_zero]
      exact max_eq_right ((div_le_iff₀ (by positivity)).2 (by linarith))
    change _ ≤ indicator (fun t => t.Geometry S (S + 1) ∧ t.InRegion k ∧
      |densityError (n + 1) t.large| ≤ steerLimit S 0) s
    rw [hlimit]
    exact centralWeight_le_indicator S (S + 1) k s
  exact (mul_le_mul_of_nonneg_left hstart (by positivity)).trans (by
    simpa only [E, Nat.sub_self, Nat.add_zero, Finset.sum_const_zero, sub_zero] using hseries)

theorem snap_survival (r : Fin (n + 1)) (M depth S k : ℕ) (hN : 8 ≤ n + 1)
    (hS : 64 ≤ S) (hSqrt : Real.sqrt (logCost (n + 1)) = S) :
    (1 / 64 : ℝ) * averageAt r M depth (indicator (Steering S 1 k S)) ≤
      averageAt r M (depth + 1) (indicator (Snapped S k)) := by
  classical
  have hSpos : 0 < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hlimit : steerLimit S S = 3 / (4 * (S : ℝ)) := by
    unfold steerLimit
    have hcancel : (S : ℝ) * (3 / (8 * (S : ℝ))) = 3 / 8 := by field_simp
    rw [hcancel]
    exact max_eq_left (by linarith [show 0 ≤ 3 / (4 * (S : ℝ)) by positivity])
  have h := averageAt_step r M depth (indicator (Steering S 1 k S)) (indicator (Snapped S k)) (1 / 64) 0 le_rfl
    (fun s => by
      by_cases hs : s.Steering S 1 k S
      · rw [indicator, if_pos hs, mul_one, sub_zero]
        exact s.mean_snap_step S k hN hS hSqrt (by simpa only [Steering, hlimit] using hs)
      · rw [indicator, if_neg hs, mul_zero, sub_zero]
        unfold mean
        exact div_nonneg (Finset.sum_nonneg fun a _ => s.after_nonneg a _ (indicator_nonneg _)) (by positivity))
  simpa only [sub_zero] using h

end PairedState
end OnlineListLabeling.Counterexample

/- Counterexamples/ThresholdPrefix.lean -/
namespace OnlineListLabeling.Counterexample
namespace PairedState

variable {n : ℕ} {r : Fin (n + 1)}

def Prefix (Q S i depth : ℕ) (s : PairedState r) : Prop :=
  s.Geometry S (i - depth) ∧ |densityError (n + 1) s.large| ≤ (depth : ℝ) / S ∧
    if depth < 3 then s.large.firstRank = 0 ∧ s.large.firstSlot = 0
    else 7 * Q ≤ 4 * s.large.firstRank ∧ 4 * s.large.firstRank ≤ 9 * Q ∧ Q ≤ s.large.firstSlot

private theorem prefix_nominal (Q S i l : ℕ) (hi : l ≤ i) (hl : l ≤ 4)
    (hN : n + 1 = 16 * Q) (hroot : (16 : ℝ) * (S : ℝ) * (2 : ℝ) ^ i = (n + 1 : ℕ))
    {s : PairedState r} (hs : s.Geometry S (i - l)) :
    nominal (n + 1) s.large.level = (2 : ℝ) ^ (4 - l) * Q := by
  have hN' : ((n + 1 : ℕ) : ℝ) = 16 * (Q : ℝ) := by exact_mod_cast hN
  apply mul_right_cancel₀ (show (2 : ℝ) ^ l ≠ 0 by positivity)
  calc
    _ = 16 * (S : ℝ) * (2 : ℝ) ^ i := by rw [hs.1, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
    _ = 16 * (Q : ℝ) := hroot.trans hN'
    _ = (2 : ℝ) ^ (4 - l) * Q * (2 : ℝ) ^ l := by
      rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hl]
      norm_num

private theorem prefix_advance (s t : PairedState r) (Q S i l : ℕ) (hi : 8 ≤ i) (hl : l < 4)
    (hN : n + 1 = 16 * Q) (hNbig : 8 ≤ n + 1) (hS : 64 ≤ S)
    (hroot : (16 : ℝ) * (S : ℝ) * (2 : ℝ) ^ i = (n + 1 : ℕ))
    (hSqrt : Real.sqrt (logCost (n + 1)) = S)
    (hs : s.Prefix Q S i l) {j : Fin (n + 1)} (hj : j ∈ s.largeWindow)
    (ht : s.ChildLarge t (s.leftCount j) (decide (l = 2))) : t.Prefix Q S i (l + 1) := by
  have hS' : (64 : ℝ) ≤ S := by exact_mod_cast hS
  have hSpos : 0 < (S : ℝ) := by linarith
  have hdepth : i - l = i - (l + 1) + 1 := by omega
  have hgeom := child_geometry ht (hdepth ▸ hs.1)
  have hloc := s.local_candidate hj
  have hjump := s.jump_bound (S : ℝ) hNbig hSpos hSqrt hj
  have herror := densityError_child (by omega : 0 < n + 1) s.large (s.leftCount j) hloc.1
  have hnext_error : |densityError (n + 1) t.large| ≤ ((l + 1 : ℕ) : ℝ) / S := by
    have hsum : |densityError (n + 1) s.large| + |densityJump (n + 1) s.large (s.leftCount j)| ≤
        ((l + 1 : ℕ) : ℝ) / S := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
      exact add_le_add hs.2.1 hjump
    unfold ChildLarge at ht
    by_cases hcase : l = 2
    · simp only [hcase, decide_true, if_true] at ht
      rw [ht, herror.2]
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact hsum)
    · simp only [hcase, decide_false, Bool.false_eq_true, if_false] at ht
      rw [ht, herror.1]
      exact (abs_add_le _ _).trans hsum
  refine ⟨hgeom, hnext_error, ?_⟩
  by_cases hcase : l = 2
  · subst l
    have hprior : s.large.firstRank = 0 ∧ s.large.firstSlot = 0 := by
      have h := hs.2.2
      norm_num at h
      exact h
    have hcur := prefix_nominal Q S i 2 (by omega) (by omega) hN hroot hs.1
    norm_num at hcur
    have hx : |densityError (n + 1) s.large| ≤ 1 / 8 :=
      hs.2.1.trans ((div_le_iff₀ hSpos).2 (by norm_num; linarith))
    let w := s.centralWindows (S : ℝ) (i - 2) hNbig hS' hSqrt (by omega) hs.1.1 hx
    have hrad : radius (n + 1) counterexampleTheta s.large ≤ (Q : ℝ) / 8 := by
      have hfactor := hcur.symm.trans hs.1.1
      nlinarith [w.largeRadiusHi, mul_nonneg (show (0 : ℝ) ≤ (S : ℝ) - 4 by linarith)
        (show (0 : ℝ) ≤ 2 ^ (i - 2) by positivity)]
    have hcnt := count_eq_of_densityError (by omega : 0 < n + 1) s.large
    rw [hcur] at hcnt
    have ha := abs_le.mp hx
    have hQ : (0 : ℝ) ≤ Q := by positivity
    have hcountLo : (31 / 8 : ℝ) * Q ≤ s.large.count := by nlinarith [mul_nonneg hQ (sub_nonneg.mpr ha.1)]
    have hcountHi : (s.large.count : ℝ) ≤ (33 / 8 : ℝ) * Q := by nlinarith [mul_nonneg hQ (sub_nonneg.mpr ha.2)]
    have habs := abs_le.mp (hloc.2.trans hrad)
    have hfirstLo : 7 * Q ≤ 4 * s.leftCount j := by
      exact_mod_cast (show (7 : ℝ) * Q ≤ 4 * (s.leftCount j : ℝ) by linarith [habs.1])
    have hfirstHi : 4 * s.leftCount j ≤ 9 * Q := by
      exact_mod_cast (show (4 : ℝ) * (s.leftCount j : ℝ) ≤ 9 * Q by linarith [habs.2])
    have hw : s.large.width = 6 * Q := by
      have hh := hcur.symm.trans hs.1.1
      exact_mod_cast (show (s.large.width : ℝ) = 6 * (Q : ℝ) by rw [hs.1.2]; push_cast; linarith)
    unfold ChildLarge at ht
    simp only [decide_true, if_true] at ht
    simp [ht, rightSubproblem, hprior.1, hprior.2, hw, hfirstLo, hfirstHi]
    omega
  · unfold ChildLarge at ht
    simp only [hcase, decide_false, Bool.false_eq_true, if_false] at ht
    have he : (l + 1 < 3) = (l < 3) := propext (by omega)
    simp only [he, ht, leftSubproblem]
    exact hs.2.2

private theorem prefix_step (s : PairedState r) (Q S i l : ℕ) (hi : 8 ≤ i) (hl : l < 4)
    (hN : n + 1 = 16 * Q) (hNbig : 8 ≤ n + 1) (hS : 64 ≤ S)
    (hroot : (16 : ℝ) * (S : ℝ) * (2 : ℝ) ^ i = (n + 1 : ℕ))
    (hSqrt : Real.sqrt (logCost (n + 1)) = S) :
    (1 / 4 : ℝ) * indicator (Prefix Q S i l) s ≤ mean (fun z : Sample n => s.after z (indicator (Prefix Q S i (l + 1)))) := by
  classical
  by_cases hs : s.Prefix Q S i l
  · have hS' : (64 : ℝ) ≤ S := by exact_mod_cast hS
    have hx : |densityError (n + 1) s.large| ≤ 1 / 8 := by
      apply hs.2.1.trans ((div_le_iff₀ (by linarith : 0 < (S : ℝ))).2 ?_)
      have hl' : (l : ℝ) ≤ 4 := by exact_mod_cast hl.le
      linarith
    let h := s.centralWindows (S : ℝ) (i - l) hNbig hS' hSqrt (by omega) hs.1.1 hx
    have hratio := s.commonWindow_ratio h hS' (by omega : 4 ≤ i - l)
    have hstep := s.mean_after_ge_selected h (s.largeWindow ∩ s.smallWindow) (by rfl)
      (fun _ => decide (l = 2)) (indicator (Prefix Q S i (l + 1))) (indicator_nonneg _) 1
      (fun j hj t ht => by
        have hgood := prefix_advance s t Q S i l hi hl hN hNbig hS hroot hSqrt hs (Finset.mem_inter.mp hj).1 ht
        rw [indicator, if_pos hgood])
    rw [indicator, if_pos hs, mul_one]
    exact (show (1 / 4 : ℝ) ≤ 1 * _ by linarith only [hratio]).trans hstep
  · rw [indicator, if_neg hs, mul_zero]
    unfold mean
    exact div_nonneg (Finset.sum_nonneg fun a _ => s.after_nonneg a _ (indicator_nonneg _)) (by positivity)

private theorem zeroPrefixMass (r : Fin (n + 1)) (M Q S i : ℕ)
    (hNbig : 8 ≤ n + 1)
    (hroot : (16 : ℝ) * (S : ℝ) * (2 : ℝ) ^ i = (n + 1 : ℕ))
    (hwidth : M = 24 * S * (2 : ℕ) ^ i) : averageAt r M 0 (indicator (Prefix Q S i 0)) = 1 := by
  let root : PairedState r := ⟨⟨0, 0, n + 1, 0, M⟩, ⟨0, 0, n, 0, M⟩, ErasedInterval.root M n r⟩
  have hgeom : root.Geometry S i := ⟨by simpa [root, nominal] using hroot.symm, hwidth⟩
  have hden : (↑(n + 1) : ℝ) ≠ 0 := by positivity
  have herr : densityError (n + 1) root.large = 0 := by
    change 4 * (((n + 1 : ℕ) : ℝ) / nominal (n + 1) 0 - 1) = 0
    rw [nominal, pow_zero, div_one, div_self hden]
    ring
  have hp : Prefix Q S i 0 root := by simp [Prefix, hgeom, herr, root]
  change mean (fun _ : Fin 0 → Sample n => indicator (Prefix Q S i 0) root) = 1
  rw [indicator, if_pos hp]
  unfold mean
  simp

/-- The first four prescribed directions put the path strictly inside the real crop. -/
theorem prefix_survival (r : Fin (n + 1)) (M Q S i : ℕ) (hi : 8 ≤ i) (hq : r.val ≤ Q)
    (hN : n + 1 = 16 * Q) (hNbig : 8 ≤ n + 1) (hS : 64 ≤ S)
    (hroot : (16 : ℝ) * (S : ℝ) * (2 : ℝ) ^ i = (n + 1 : ℕ))
    (hwidth : M = 24 * S * (2 : ℕ) ^ i) (hSqrt : Real.sqrt (logCost (n + 1)) = S) :
    (1 / 512 : ℝ) ≤ averageAt r M 4 (centralWeight S (i - 4) (4 * Q)) := by
  let E := fun l => averageAt r M l (indicator (Prefix Q S i l))
  have hstep (l : ℕ) (hl : l < 4) : (1 / 4 : ℝ) * E l ≤ E (l + 1) := by
    have h := averageAt_step r M l (indicator (Prefix Q S i l)) (indicator (Prefix Q S i (l + 1)))
      (1 / 4) 0 le_rfl (fun s => by simpa only [sub_zero] using prefix_step s Q S i l hi hl hN hNbig hS hroot hSqrt)
    simpa only [E, sub_zero] using h
  have h0 : E 0 = 1 := zeroPrefixMass r M Q S i hNbig hroot hwidth
  have h₁ : (1 / 4 : ℝ) ≤ E 1 := by simpa [h0] using hstep 0 (by decide)
  have h₂ : (1 / 16 : ℝ) ≤ E 2 := by linarith [hstep 1 (by decide)]
  have h₃ : (1 / 64 : ℝ) ≤ E 3 := by linarith [hstep 2 (by decide)]
  have h₄ : (1 / 256 : ℝ) ≤ E 4 := by linarith [hstep 3 (by decide)]
  have hreward : averageAt r M 4 (fun s => (1 / 2 : ℝ) * indicator (Prefix Q S i 4) s) ≤
      averageAt r M 4 (centralWeight S (i - 4) (4 * Q)) := by
    apply averageAt_mono
    intro s
    classical
    by_cases hs : s.Prefix Q S i 4
    · have hS' : (64 : ℝ) ≤ S := by exact_mod_cast hS
      have hx : |densityError (n + 1) s.large| ≤ 1 / 16 :=
        hs.2.1.trans ((div_le_iff₀ (by positivity)).2 (by linarith))
      have hx' := hx.trans (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8)
      have hb := hs.2.2
      norm_num at hb
      have hU := prefix_nominal Q S i 4 (by omega) le_rfl hN hroot hs.1
      norm_num at hU
      have hcount := count_eq_of_densityError (by omega : 0 < n + 1) s.large
      rw [hU] at hcount
      have hQ : (0 : ℝ) ≤ Q := by positivity
      have hCountHi : (s.large.count : ℝ) ≤ (33 / 32 : ℝ) * Q :=
        by nlinarith [mul_nonneg hQ (sub_nonneg.mpr (abs_le.mp hx').2)]
      have hCountHi' : 32 * s.large.count ≤ 33 * Q := by
        exact_mod_cast (show (32 : ℝ) * (s.large.count : ℝ) ≤ 33 * Q by linarith)
      have hpos : 0 < Q := by omega
      have hreg : s.InRegion (4 * Q) := ⟨by omega, by omega, by omega⟩
      rw [indicator, if_pos hs, mul_one, centralWeight, if_pos (show s.Geometry S (i - 4) ∧ s.InRegion (4 * Q) from ⟨hs.1, hreg⟩)]
      exact centralPotential_half hx
    · rw [indicator, if_neg hs, mul_zero]
      exact centralWeight_nonneg _ _ _ _
  have he : averageAt r M 4 (fun s => (1 / 2 : ℝ) * indicator (Prefix Q S i 4) s) = (1 / 2 : ℝ) * E 4 := by
    unfold E averageAt
    rw [← mean_mul_left]
    congr 1
    funext samples
    cases trace r M counterexampleTheta 4 samples <;> simp
  rw [he] at hreward
  exact (show (1 / 512 : ℝ) ≤ (1 / 2 : ℝ) * E 4 by linarith).trans hreward

end PairedState
end OnlineListLabeling.Counterexample

/- Counterexamples/ThresholdCharges.lean -/
namespace OnlineListLabeling.Counterexample

private noncomputable def largeTree {m n : ℕ} (ε : ℝ) (t : PriorityTable (2 * m) (m + n + 1)) : ZenoTree :=
  zenoTree (2 * m) (m + n + 1) (ε / (2 + ε)) t.priority

private noncomputable def smallTree {m n : ℕ} (ε : ℝ) (q : Fin (m + 1))
    (t : PriorityTable (2 * m) (m + n + 1)) : ZenoTree :=
  zenoTree (2 * m) (m + n) (ε / (2 + ε)) (retainedPriority (liftedRank q (0 : Fin (n + 1))) t.priority)

/-- A matched off-path block that switches between a leaf and a split at radius two. -/
structure ThresholdPath {m n depth : ℕ} (ε : ℝ) (q : Fin (m + 1))
    (t : PriorityTable (2 * m) (m + n + 1)) (path : Fin depth → Bool) where
  node : Subproblem
  quarterCount : ℕ
  fuel : ℕ
  smallFuel : ℕ
  smallStart : ℕ
  originalRank : ℕ
  ambientSize : 8 ≤ m + n + 1
  countLower : 2 ≤ quarterCount
  count_eq : node.count = 4 * quarterCount
  width_eq : node.width = 6 * quarterCount
  nominal : ((m + n + 1 : ℕ) : ℝ) / 2 ^ node.level = node.count
  parameter : ε / (2 + ε) = 4 * Real.sqrt (logCost (m + n + 1)) / node.count
  largePath : geometricSubtree (largeTree ε t) depth path = some (originalRank,
    buildZenoTree (m + n + 1) (ε / (2 + ε)) t.priority (fuel + 1) node)
  smallPath : geometricSubtree (smallTree ε q t) depth path = some (originalRank - 1,
    buildZenoTree (m + n) (ε / (2 + ε))
      (retainedPriority (liftedRank q (0 : Fin (n + 1))) t.priority)
      smallFuel {node with firstRank := smallStart})
  cropLower : q.val < originalRank
  cropUpper : originalRank + 2 < q.val + n + 1
  slotLower : q.val ≤ node.firstSlot
  minimum : ∀ j ∈ node.candidates (m + n + 1) (ε / (2 + ε)), j ≠ 2 * quarterCount + 1 →
    t.priority node.level (node.firstRank + (2 * quarterCount + 1)) <
      t.priority node.level (node.firstRank + j)

private theorem treeRoot (N : ℕ) (θ : ℝ) (p : Priority) (fuel : ℕ) (s : Subproblem) :
    (buildZenoTree N θ p fuel s).root = s := by
  cases fuel with
  | zero => rfl
  | succ fuel => by_cases hs : (s.candidates N θ).length ≤ 4 <;>
      simp [buildZenoTree, hs, ZenoTree.root]

private theorem sameNodeAfterRankShift (u v : Subproblem) (hlevel : v.level = u.level)
    (hc : v.count = u.count) (hslot : v.firstSlot = u.firstSlot) (hw : v.width = u.width) :
    v = {u with firstRank := v.firstRank} := by
  cases u
  cases v
  simp_all

/-- The computation on the shared priority prefix certifies a threshold path in the
two actual canonical trees. The priority at the terminal node supplies `minimum`. -/
theorem thresholdPath_of_trace {m n depth : ℕ} (ε : ℝ) (q : Fin (m + 1))
    (t : PriorityTable (2 * m) (m + n + 1)) (path : Fin depth → Bool)
    (hdepth : depth ≤ Nat.log2 (2 * m))
    (s : PairedState (liftedRank q (0 : Fin (n + 1))))
    (htrace : PairedState.trace (liftedRank q (0 : Fin (n + 1))) (2 * m) (ε / (2 + ε)) depth
      (fun d => (t (d.castLE (by omega)), path d)) = some s)
    (a : ℕ) (hN : 8 ≤ m + n + 1) (ha : 2 ≤ a)
    (hc : s.large.count = 4 * a) (hw : s.large.width = 6 * a)
    (hD : ((m + n + 1 : ℕ) : ℝ) / 2 ^ s.large.level = s.large.count)
    (hparam : ε / (2 + ε) = 4 * Real.sqrt (logCost (m + n + 1)) / s.large.count)
    (hq : q.val < s.large.firstRank) (hupper : s.large.firstRank + 2 < q.val + n + 1)
    (hslot : q.val ≤ s.large.firstSlot)
    (hmin : ∀ j ∈ s.large.candidates (m + n + 1) (ε / (2 + ε)), j ≠ 2 * a + 1 →
      t.priority s.large.level (s.large.firstRank + (2 * a + 1)) <
        t.priority s.large.level (s.large.firstRank + j)) : Nonempty (ThresholdPath ε q t path) := by
  let r := liftedRank q (0 : Fin (n + 1))
  let fuel := Nat.log2 (2 * m) - depth
  let samples : Fin depth → PairedState.Sample (m + n) :=
    fun d => (t (d.castLE (by omega)), path d)
  have hscore (d : Fin depth) (j : Fin (m + n + 1)) :
      t.priority d.val j.val = ((samples d).1 j).val := by
    simp [samples, PriorityTable.priority, Fin.castLE, j.isLt,
      show d.val < Nat.log2 (2 * m) + 1 by have := d.isLt; omega]
  obtain ⟨_, hL, hS⟩ := PairedState.trace_matches r (2 * m) (ε / (2 + ε)) t.priority
    depth (fuel + 1) samples hscore htrace
  have hfuel : fuel + 1 + depth = Nat.log2 (2 * m) + 1 := by dsimp [fuel]; omega
  rw [hfuel] at hL hS
  have hr : r.val = q.val := by simp [r, liftedRank]
  have hout : r.val < s.large.firstRank := by rw [hr]; exact hq
  have hsame := s.aligned.notContaining_count (Or.inl hout)
  have hstart : s.small.firstRank = s.large.firstRank - 1 := by
    rw [s.aligned.start, eraseBoundary, if_pos hout]
  have hnode := sameNodeAfterRankShift s.large s.small s.aligned.level hsame
    s.aligned.firstSlot s.aligned.width
  refine ⟨{
    node := s.large
    quarterCount := a
    fuel := fuel
    smallFuel := fuel + 1
    smallStart := s.small.firstRank
    originalRank := s.large.firstRank
    ambientSize := hN
    countLower := ha
    count_eq := hc
    width_eq := hw
    nominal := hD
    parameter := hparam
    largePath := hL
    smallPath := ?_
    cropLower := hq
    cropUpper := hupper
    slotLower := hslot
    minimum := hmin }⟩
  change geometricSubtree (smallTree ε q t) depth path = _ at hS
  exact hS.trans (congrArg some (Prod.ext hstart (congrArg (buildZenoTree (m + n)
    (ε / (2 + ε)) (retainedPriority r t.priority) (fuel + 1)) hnode)))

namespace ThresholdPath

variable {m n depth : ℕ} {ε : ℝ} {q : Fin (m + 1)}
  {t : PriorityTable (2 * m) (m + n + 1)} {path : Fin depth → Bool}

def realRank (w : ThresholdPath ε q t path) : Fin n :=
  ⟨w.originalRank + 2 - (q.val + 1), by have := w.cropLower; have := w.cropUpper; omega⟩

/-- The same surviving real rank is in different slots in the two cropped layouts. -/
theorem moves (w : ThresholdPath ε q t path) :
    let a := cropShift q (zenoPair (2 * m) (m + n) (ε / (2 + ε))
      (liftedRank q (0 : Fin (n + 1))) t)
    a.1 w.realRank ≠ a.2 ((0 : Fin (n + 1)).succAbove w.realRank) := by
  let θ := ε / (2 + ε)
  let r := liftedRank q (0 : Fin (n + 1))
  let p := t.priority
  let p' := retainedPriority r p
  let u := buildZenoTree (m + n + 1) θ p (w.fuel + 1) w.node
  let v := buildZenoTree (m + n) θ p' w.smallFuel {w.node with firstRank := w.smallStart}
  have hminimal : ∀ j ∈ w.node.candidates (m + n + 1)
      (4 * Real.sqrt (logCost (m + n + 1)) / w.node.count), j ≠ 2 * w.quarterCount + 1 →
        p w.node.level (w.node.firstRank + (2 * w.quarterCount + 1)) <
          p w.node.level (w.node.firstRank + j) := by
    rw [← w.parameter]
    exact w.minimum
  have hlocal := centeredSubproblemMovesThird w.node (m + n + 1) w.quarterCount w.fuel
    w.smallFuel w.smallStart p p' w.ambientSize w.countLower w.count_eq w.width_eq w.nominal hminimal
  change (buildZenoTree (m + n + 1 - 1) _ p' w.smallFuel _).slot 2 = _ ∧
    (buildZenoTree (m + n + 1) _ p (w.fuel + 1) w.node).slot 2 = _ at hlocal
  simp only [Nat.add_sub_cancel, ← w.parameter] at hlocal
  have hu : 2 < u.root.count := by
    simp only [u, treeRoot, w.count_eq]
    have := w.countLower
    omega
  have hv : 2 < v.root.count := by
    simp only [v, treeRoot, w.count_eq]
    have := w.countLower
    omega
  have hl := (geometricSubtree_bound_slot (largeTree ε t)
    (build_hasRankIntervals _ _ _ _ _) depth path w.largePath).2 2 hu
  have hs := (geometricSubtree_bound_slot (smallTree ε q t)
    (build_hasRankIntervals _ _ _ _ _) depth path w.smallPath).2 2 hv
  have hqSmall : q.val + w.realRank.val = w.originalRank - 1 + 2 := by
    have := w.cropLower
    unfold realRank
    simp only
    omega
  have hqLarge : q.val + ((0 : Fin (n + 1)).succAbove w.realRank).val = w.originalRank + 2 := by
    rw [Fin.succAbove_zero, Fin.val_succ]
    have := w.cropLower
    omega
  change (smallTree ε q t).slot (q.val + w.realRank.val) - q.val ≠
    (largeTree ε t).slot (q.val + ((0 : Fin (n + 1)).succAbove w.realRank).val) - q.val
  rw [hqSmall, hqLarge, hs, hl]
  change v.slot 2 - q.val ≠ u.slot 2 - q.val
  change v.slot 2 = _ ∧ u.slot 2 = _ at hlocal
  rw [hlocal.1, hlocal.2]
  have := w.slotLower
  omega

private theorem eq_of_rank_eq {path' : Fin depth → Bool}
    (w : ThresholdPath ε q t path) (w' : ThresholdPath ε q t path')
    (h : w.realRank = w'.realRank) : path = path' := by
  have he := congrArg Fin.val h
  change w.originalRank + 2 - (q.val + 1) = w'.originalRank + 2 - (q.val + 1) at he
  have hbound := w.cropLower
  have hbound' := w'.cropLower
  apply geometricPaths_eq_of_commonRank (largeTree ε t) (build_hasRankIntervals _ _ _ _ _)
    depth path path' w.largePath w'.largePath (j := 2) (j' := 2)
  · simp only [treeRoot, w.count_eq]
    have := w.countLower
    omega
  · simp only [treeRoot, w'.count_eq]
    have := w'.countLower
    omega
  · omega

end ThresholdPath

noncomputable def thresholdPathProbabilityAt (m n : ℕ) (ε : ℝ) (depth : ℕ) (q : Fin (m + 1)) : ℝ := by
  classical
  exact mean (fun t : PriorityTable (2 * m) (m + n + 1) => mean (fun path : Fin depth → Bool =>
    if Nonempty (ThresholdPath ε q t path) then (1 : ℝ) else 0))

noncomputable def thresholdPathProbability (m n : ℕ) (ε : ℝ) (depth : ℕ) : ℝ :=
  mean (thresholdPathProbabilityAt m n ε depth)

private theorem thresholdPathProbabilityAt_nonneg (m n : ℕ) (ε : ℝ) (depth : ℕ) (q : Fin (m + 1)) :
    0 ≤ thresholdPathProbabilityAt m n ε depth q := by
  classical
  unfold thresholdPathProbabilityAt mean
  positivity

/-- A conditional probability bound on a prefix of shifts contributes its mass under the
uniform shift. This counts the full prefix rather than a single choice of shift. -/
theorem thresholdPathProbability_ge_of_shiftPrefix (m n depth Q : ℕ) (ε p : ℝ) (hQ : Q ≤ m)
    (hp : ∀ q : Fin (m + 1), q.val ≤ Q → p ≤ thresholdPathProbabilityAt m n ε depth q) :
    (((Q + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * p ≤ thresholdPathProbability m n ε depth := by
  classical
  let e : Fin (Q + 1) ↪ Fin (m + 1) := Fin.castLEEmb (Nat.add_le_add_right hQ 1)
  let T := (Finset.univ : Finset (Fin (Q + 1))).map e
  have hT (q) (hq : q ∈ T) : q.val ≤ Q := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    change j.val ≤ Q
    exact Nat.le_of_lt_succ j.isLt
  have hc : T.card = Q + 1 := by simp [T]
  have hs : ((Q + 1 : ℕ) : ℝ) * p ≤ ∑ q, thresholdPathProbabilityAt m n ε depth q := by
    calc
      _ = ∑ _q ∈ T, p := by rw [Finset.sum_const, nsmul_eq_mul, hc]
      _ ≤ ∑ q ∈ T, thresholdPathProbabilityAt m n ε depth q :=
        Finset.sum_le_sum fun q hq => hp q (hT q hq)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun q _ _ =>
        thresholdPathProbabilityAt_nonneg m n ε depth q
  unfold thresholdPathProbability mean
  rw [Fintype.card_fin, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hs (by positivity)

/-- Multiply the threshold path probability by the number of paths to count relabelings. -/
theorem shiftedMeanCost_ge_thresholdPathProbability (m n : ℕ) (ε : ℝ) (depth : ℕ) :
    (2 : ℝ) ^ depth * thresholdPathProbability m n ε depth ≤ shiftedMeanCost m n ε 0 := by
  classical
  let good := fun (qt : Fin (m + 1) × PriorityTable (2 * m) (m + n + 1)) (path : Fin depth → Bool) =>
    Nonempty (ThresholdPath ε qt.1 qt.2 path)
  let witness := fun qt (path : {p // good qt p}) => Classical.choice path.property
  unfold thresholdPathProbability thresholdPathProbabilityAt
  rw [← mean_prod (fun qt : Fin (m + 1) × PriorityTable (2 * m) (m + n + 1) =>
    mean (fun path : Fin depth → Bool => if good qt path then (1 : ℝ) else 0))]
  apply shiftedMeanCost_ge_pathCharges m n ε 0 depth good (fun qt path => (witness qt path).realRank)
  · intro qt p p' h
    exact Subtype.ext ((witness qt p).eq_of_rank_eq (witness qt p') h)
  · intro qt path
    exact (witness qt path).moves

/-- The remaining probabilistic input for the exact negation of the old statement is a
lower bound on the mass of concrete threshold paths, including the random shift. -/
theorem not_denseBound_of_thresholdPathProbability (c C : ℝ) (hc : 0 < c) (b₀ : ℕ)
    (hprob : ∀ b ≥ b₀,
      let h : ℕ := 4 ^ b
      let k : ℕ := 2 ^ (h - 2)
      c * Real.exp (-C * Real.sqrt h) ≤
        thresholdPathProbability (3 * k) (k - 1) (2 / 3) (h - (b + 4))) :
    ¬ (∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∃ P : HistoryIndependent m (denseCeiling m ε), P.symmetric ∧
          Realizes P (fun n r => shiftedZenoLaw m n ε r) ∧
          ∀ (n : ℕ) (h : n + 1 ≤ denseCeiling m ε) (r : Fin (n + 1)), n₀ ≤ n + 1 →
            P.insertCost h r ≤ A / ε * logThreeHalves m ∧
            P.deleteCost h r ≤ A / ε * logThreeHalves m) := by
  apply not_denseBound_of_shiftedLowerBound (c / 16) C (by positivity)
  apply Filter.frequently_atTop.2
  intro a
  let b := max b₀ (max 3 a)
  let h : ℕ := 4 ^ b
  let k : ℕ := 2 ^ (h - 2)
  let i : ℕ := h - (b + 4)
  have hb : 3 ≤ b := (le_max_left 3 a).trans (le_max_right b₀ _)
  have hb₀ : b₀ ≤ b := le_max_left _ _
  have hah : a ≤ h := by
    apply ((le_max_right 3 a).trans (le_max_right b₀ _)).trans
    dsimp [h]
    exact (Nat.lt_two_pow_self (n := b)).le.trans (Nat.pow_le_pow_left (by decide) b)
  obtain ⟨_, hD, _, _⟩ := counterexampleDyadicParameters b hb
  have hroot : Real.sqrt (h : ℝ) = (2 : ℝ) ^ b := by
    dsimp [h]
    push_cast
    rw [show (4 : ℝ) ^ b = ((2 : ℝ) ^ b) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hD' : (2 : ℝ) ^ h / (2 : ℝ) ^ i = (2 : ℝ) ^ (b + 4) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hD
  have hpow : (2 : ℝ) ^ h / Real.sqrt h = (2 : ℝ) ^ i * 16 := by
    rw [hroot]
    have he := (div_eq_iff (show (2 : ℝ) ^ i ≠ 0 by positivity)).1 hD'
    rw [he, pow_add]
    norm_num
    field_simp
  refine ⟨h, hah, (2 / 3 : ℝ), by norm_num, by norm_num, ?_⟩
  change c / 16 * ((2 : ℝ) ^ h / Real.sqrt h) * Real.exp (-C * Real.sqrt h) ≤
    shiftedMeanCost (3 * k) (k - 1) (2 / 3) 0
  have hp := hprob b hb₀
  change c * Real.exp (-C * Real.sqrt h) ≤ thresholdPathProbability (3 * k) (k - 1) (2 / 3) i at hp
  calc
    _ = (2 : ℝ) ^ i * (c * Real.exp (-C * Real.sqrt h)) := by rw [hpow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      (shiftedMeanCost_ge_thresholdPathProbability _ _ _ _)

/-- For the dyadic family it suffices to prove the success bound at each fixed deletion
rank in the first sixteenth of the ambient ranks. -/
theorem not_denseBound_of_fixedShiftPathProbability (c C : ℝ) (hc : 0 < c) (b₀ : ℕ)
    (hprob : ∀ b ≥ b₀,
      let h : ℕ := 4 ^ b
      let k : ℕ := 2 ^ (h - 2)
      ∀ q : Fin (3 * k + 1), q.val ≤ 2 ^ (h - 4) →
        c * Real.exp (-C * Real.sqrt h) ≤
          thresholdPathProbabilityAt (3 * k) (k - 1) (2 / 3) (h - (b + 4)) q) :
    ¬ (∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∃ P : HistoryIndependent m (denseCeiling m ε), P.symmetric ∧
          Realizes P (fun n r => shiftedZenoLaw m n ε r) ∧
          ∀ (n : ℕ) (h : n + 1 ≤ denseCeiling m ε) (r : Fin (n + 1)), n₀ ≤ n + 1 →
            P.insertCost h r ≤ A / ε * logThreeHalves m ∧
            P.deleteCost h r ≤ A / ε * logThreeHalves m) := by
  apply not_denseBound_of_thresholdPathProbability (c / 12) C (by positivity) (max b₀ 1)
  intro b hb
  let h : ℕ := 4 ^ b
  let k : ℕ := 2 ^ (h - 2)
  let Q : ℕ := 2 ^ (h - 4)
  have hb₀ : b₀ ≤ b := (le_max_left _ _).trans hb
  have hh : 4 ≤ h := calc
    4 = 4 ^ (1 : ℕ) := by decide
    _ ≤ h := Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) ((le_max_right b₀ 1).trans hb)
  have hk : k = 4 * Q := by
    dsimp only [k, Q]
    rw [show h - 2 = 2 + (h - 4) by omega, pow_add]
    rfl
  have hmass : (1 / 12 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) / ((3 * k + 1 : ℕ) : ℝ) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [hk]
    push_cast
    linarith
  calc
    _ = (1 / 12 : ℝ) * (c * Real.exp (-C * Real.sqrt h)) := by ring
    _ ≤ (((Q + 1 : ℕ) : ℝ) / ((3 * k + 1 : ℕ) : ℝ)) *
        (c * Real.exp (-C * Real.sqrt h)) := mul_le_mul_of_nonneg_right hmass (by positivity)
    _ ≤ _ := thresholdPathProbability_ge_of_shiftPrefix (3 * k) (k - 1) _ Q (2 / 3) _
      (by omega) (hprob b hb₀)

end OnlineListLabeling.Counterexample

/- Counterexamples/ThresholdTerminal.lean -/
namespace OnlineListLabeling.Counterexample

private theorem mean_comm {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    mean (fun a => mean (fun b => f a b)) = mean (fun b => mean (fun a => f a b)) := by
  rw [← mean_prod (fun z : α × β => f z.1 z.2), ← mean_prod (fun z : β × α => f z.2 z.1)]
  exact mean_equiv (Equiv.prodComm β α) (fun z : α × β => f z.1 z.2)

private theorem mean_prefix_last {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    (depth total : ℕ) (h : depth < total) (f : (Fin depth → α × β) → α → ℝ) :
    mean (fun p => mean (f p)) =
      mean (fun a : Fin total → α => mean (fun b : Fin depth → β =>
        f (fun d => (a (d.castLE (by omega)), b d)) (a ⟨depth, h⟩))) := by
  rw [mean_zipped]
  let F := fun a : Fin (depth + 1) → α => mean (fun b : Fin depth → β =>
    f (fun d => (a d.castSucc, b d)) (a (Fin.last depth)))
  calc
    _ = mean (fun a : Fin depth → α => mean (fun z : α => mean (fun b : Fin depth → β =>
        f (fun d => (a d, b d)) z))) := by
      congr 1
      funext a
      exact mean_comm (fun (b : Fin depth → β) (z : α) => f (fun d => (a d, b d)) z)
    _ = mean F := by
      rw [mean_snoc]
      unfold F
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    _ = _ := by
      rw [← mean_prefix (show depth + 1 ≤ total by omega) F]
      rfl

namespace PairedState

variable {n : ℕ} {r : Fin (n + 1)}

def HighestSelected (S : ℕ) (π : Equiv.Perm (Fin (n + 1))) (s : PairedState r) : Prop :=
  ∃ j ∈ s.largeWindow, j.val = s.large.firstRank + (8 * S + 1) ∧
    ∀ j' ∈ s.largeWindow, π j ≤ π j'

theorem mean_highest_selected (s : PairedState r) (S k : ℕ) (hS : 64 ≤ S)
    (hSqrt : Real.sqrt (logCost (n + 1)) = S) (h : s.Snapped S k) :
    mean (fun π : Equiv.Perm (Fin (n + 1)) => indicator (HighestSelected S π) s) = 1 / 5 := by
  classical
  have hSpos : 0 < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hU : nominal (n + 1) s.large.level = 16 * (S : ℝ) := by simpa using h.1.1
  have hcount : (s.large.count : ℝ) = 16 * (S : ℝ) := by exact_mod_cast h.2.2
  have hx : densityError (n + 1) s.large = 0 := by
    unfold densityError
    rw [hcount, hU, div_self (by positivity)]
    ring
  have hR : radius (n + 1) counterexampleTheta s.large = 2 := by
    rw [radius_eq_densityError, hx, hU, hSqrt, abs_zero, sub_zero]
    field_simp
    ring
  have hCard : s.largeWindow.card = 5 := (nativeWindow_card ..).trans
    (centeredWindowAtTwo s.large (n + 1) (8 * S) counterexampleTheta (by omega)
      (h.2.2.trans (by ring)) hR)
  let a := 8 * S + 1
  have ha : a < s.large.count := by dsimp [a]; rw [h.2.2]; omega
  let j : Fin (n + 1) := ⟨s.large.firstRank + a, by have := s.aligned.bound; omega⟩
  have hj : j ∈ s.largeWindow := (mem_nativeWindow j).2 ⟨a, mem_candidates.mpr ⟨ha, by
    rw [hR]; push_cast [a]; linarith, by rw [hR]; push_cast [a]; linarith⟩, rfl⟩
  have hJ : s.largeWindow.Nonempty := ⟨j, hj⟩
  have hchoice (π : Equiv.Perm (Fin (n + 1))) : s.HighestSelected S π ↔ pivot s.largeWindow hJ π = j := by
    rw [pivot_eq_iff]
    constructor
    · rintro ⟨x, hx, he, hmin⟩
      have he' : x = j := Fin.ext he
      subst x
      exact ⟨hx, hmin⟩
    · intro p
      exact ⟨j, p.1, rfl, p.2⟩
  have hmean := meanPivotMem s.largeWindow hJ {j} (Finset.singleton_subset_iff.mpr hj)
  simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, hCard] at hmean
  simpa only [indicator, hchoice, Nat.cast_ofNat] using hmean

end PairedState

open PairedState

/-- The terminal permutation is fresh, so each snapped path contributes one fifth of
its probability to the original shifted-law success event. -/
theorem threshold_probability_ge_snapped (m n depth S : ℕ) (q : Fin (m + 1)) (hS : 64 ≤ S)
    (hd : depth ≤ Nat.log2 (2 * m)) (hN : 8 ≤ m + n + 1)
    (hSqrt : Real.sqrt (logCost (m + n + 1)) = S) :
    (1 / 5 : ℝ) * averageAt (liftedRank q (0 : Fin (n + 1))) (2 * m) depth (indicator (Snapped S (n + 1))) ≤
      thresholdPathProbabilityAt m n (2 / 3) depth q := by
  classical
  let r := liftedRank q (0 : Fin (n + 1))
  let f := fun (p : Fin depth → Sample (m + n)) (π : Equiv.Perm (Fin (m + n + 1))) =>
    (trace r (2 * m) counterexampleTheta depth p).elim 0
      (indicator (fun s => s.Snapped S (n + 1) ∧ s.HighestSelected S π))
  have hval (p : Fin depth → Sample (m + n)) :
      (1 / 5 : ℝ) * (trace r (2 * m) counterexampleTheta depth p).elim 0 (indicator (Snapped S (n + 1))) =
        mean (f p) := by
    unfold f
    cases he : trace r (2 * m) counterexampleTheta depth p
    · simp [mean]
    · rename_i s
      by_cases hs : s.Snapped S (n + 1)
      · simpa only [Option.elim_some, indicator, hs, true_and, if_true, mul_one] using
          (s.mean_highest_selected S (n + 1) hS hSqrt hs).symm
      · simp [indicator, hs, mean]
  change (1 / 5 : ℝ) * averageAt r (2 * m) depth (indicator (Snapped S (n + 1))) ≤ _
  have heval : (1 / 5 : ℝ) * averageAt r (2 * m) depth (indicator (Snapped S (n + 1))) =
      mean (fun p => mean (f p)) := by
    unfold averageAt
    rw [← mean_mul_left]
    exact congrArg mean (funext hval)
  rw [heval]
  rw [mean_prefix_last depth (Nat.log2 (2 * m) + 1) (by omega) f]
  unfold thresholdPathProbabilityAt
  apply mean_mono
  intro table
  let pri : Priority := PriorityTable.priority (m := 2 * m) (k := m + n + 1) table
  apply mean_mono
  intro path
  let samples : Fin depth → Sample (m + n) := fun d => (table (d.castLE (by omega)), path d)
  let π := table ⟨depth, by omega⟩
  change f samples π ≤ indicator (fun b => Nonempty (ThresholdPath (2 / 3) q table b)) path
  unfold f
  cases ht : trace r (2 * m) counterexampleTheta depth samples
  · exact indicator_nonneg _ _
  · rename_i s
    change indicator (fun s => s.Snapped S (n + 1) ∧ s.HighestSelected S π) s ≤ _
    by_cases hw : s.Snapped S (n + 1) ∧ s.HighestSelected S π
    · have hs := hw.1
      have hθ : (2 / 3 : ℝ) / (2 + 2 / 3) = counterexampleTheta := by norm_num [counterexampleTheta]
      have htrace : trace r (2 * m) ((2 / 3 : ℝ) / (2 + 2 / 3)) depth samples = some s := by rw [hθ]; exact ht
      have hscore (d : Fin depth) (j : Fin (m + n + 1)) :
          pri d.val j.val = ((samples d).1 j).val := by
        simp [pri, PriorityTable.priority, samples, Fin.castLE, j.isLt,
          show d.val < Nat.log2 (2 * m) + 1 by have := d.isLt; omega]
      have hlevel := (trace_matches r (2 * m) counterexampleTheta pri depth 0 samples hscore ht).1
      have hscore' (j : Fin (m + n + 1)) : pri s.large.level j.val = (π j).val := by
        simp [pri, PriorityTable.priority, π, hlevel, j.isLt, show depth < Nat.log2 (2 * m) + 1 by omega]
      obtain ⟨j, _, hjval, hjmin⟩ := hw.2
      have hr : r.val = q.val := by simp [r, liftedRank]
      have ha : 2 ≤ 4 * S := by omega
      have hc : s.large.count = 4 * (4 * S) := hs.2.2.trans (by ring)
      have hwidth : s.large.width = 6 * (4 * S) := by
        rw [hs.1.2, pow_zero, mul_one]
        ring
      have hnom : ((m + n + 1 : ℕ) : ℝ) / 2 ^ s.large.level = s.large.count := by
        change nominal (m + n + 1) s.large.level = s.large.count
        rw [hs.1.1, hs.2.2]
        push_cast
        simp
      have hparam : (2 / 3 : ℝ) / (2 + 2 / 3) = 4 * Real.sqrt (logCost (m + n + 1)) / s.large.count := by
        rw [hθ, hSqrt, hs.2.2]
        push_cast
        have hSpos : 0 < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
        unfold counterexampleTheta
        field_simp
        <;> ring
      have hq : q.val < s.large.firstRank := hr ▸ hs.2.1.1
      have hslot : q.val ≤ s.large.firstSlot := hr ▸ hs.2.1.2.2
      have hupper : s.large.firstRank + 2 < q.val + n + 1 := by
        have hreg := hs.2.1.2.1
        have hn := hs.2.2
        omega
      have hmin : ∀ u ∈ s.large.candidates (m + n + 1) ((2 / 3 : ℝ) / (2 + 2 / 3)),
          u ≠ 2 * (4 * S) + 1 → pri s.large.level (s.large.firstRank + (2 * (4 * S) + 1)) <
            pri s.large.level (s.large.firstRank + u) := by
        intro u hu hne
        rw [hθ] at hu
        have hlt := (mem_candidates.mp hu).1
        let j' : Fin (m + n + 1) := ⟨s.large.firstRank + u, by have := s.aligned.bound; omega⟩
        have hj' : j' ∈ s.largeWindow := (mem_nativeWindow j').2 ⟨u, hu, rfl⟩
        have hv : j.val = s.large.firstRank + (2 * (4 * S) + 1) := by omega
        have hneq : j ≠ j' := by
          intro he
          have he' := congrArg Fin.val he
          change j.val = s.large.firstRank + u at he'
          omega
        have hfin : π j < π j' := lt_of_le_of_ne (hjmin _ hj') (π.injective.ne hneq)
        have hlt : (π j).val < (π j').val := hfin
        rw [← hscore' j, ← hscore' j', hv] at hlt
        exact hlt
      have success := thresholdPath_of_trace (2 / 3) q table path hd s htrace (4 * S) hN ha hc hwidth hnom
        hparam hq hupper hslot hmin
      rw [indicator, if_pos hw, indicator, if_pos success]
    · rw [indicator, if_neg hw]
      exact indicator_nonneg _ _

end OnlineListLabeling.Counterexample

/- Counterexamples/SuccessProbability.lean -/
namespace OnlineListLabeling.Counterexample

open PairedState

private noncomputable def earlyConstant : ℝ := Real.exp (-(2 * (8 * Real.pi ^ 2))) / 1024

private theorem earlyConstant_pos : 0 < earlyConstant := by unfold earlyConstant; positivity

private theorem early_loss_le (S : ℕ) (hS : 1024 ≤ S) : 11 / (2 : ℝ) ^ (S + 1) ≤ earlyConstant := by
  have hpow : (2 : ℝ) ^ 526 ≤ (2 : ℝ) ^ (S + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hbase : 1 / (2 : ℝ) ^ 512 ≤ Real.exp (-(2 * (8 * Real.pi ^ 2))) := by
    rw [show (2 : ℝ) ^ 512 = Real.exp ((512 : ℝ) * Real.log 2) by
      change (2 : ℝ) ^ 512 = Real.exp (((512 : ℕ) : ℝ) * Real.log 2)
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.log_two_gt_d9, Real.pi_lt_four, Real.pi_pos,
      mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) Real.pi_pos.le]
  have hsmall : (11 : ℝ) / (2 : ℝ) ^ 14 ≤ 1 / 1024 := by norm_num
  calc
    _ ≤ 11 / (2 : ℝ) ^ 526 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    _ = (11 / (2 : ℝ) ^ 14) * (1 / (2 : ℝ) ^ 512) := by
      rw [show (526 : ℕ) = 14 + 512 by decide, pow_add]
      field_simp
    _ ≤ (1 / 1024 : ℝ) * Real.exp (-(2 * (8 * Real.pi ^ 2))) :=
      mul_le_mul hsmall hbase (by positivity) (by norm_num)
    _ = earlyConstant := by unfold earlyConstant; ring

private theorem steering_power (S : ℕ) : Real.exp (-(7 * (S : ℝ))) ≤ (1 / 128 : ℝ) ^ S := by
  have hbase : Real.exp (-7) ≤ (1 / 128 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_div_iff_of_pos_left (by norm_num) (Real.exp_pos _) (by norm_num)).2
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show (2 : ℝ) ≤ Real.exp 1 from by linarith [Real.add_one_le_exp (1 : ℝ)]) 7
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  rw [show -(7 * (S : ℝ)) = (S : ℝ) * (-7) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hbase S

noncomputable def successConstant : ℝ := (1 / 5) * ((1 / 64) * earlyConstant)

theorem successConstant_pos : 0 < successConstant := by
  unfold successConstant
  exact mul_pos (by norm_num) (mul_pos (by norm_num) earlyConstant_pos)

/-- At any fixed shift in the first sixteenth of the ambient ranks, the probability of
a threshold path is at least an absolute constant times `exp (-7 √h)`. -/
theorem fixedShift_successProbability (b : ℕ) (hb : 10 ≤ b) :
    let h : ℕ := 4 ^ b
    let k : ℕ := 2 ^ (h - 2)
    ∀ q : Fin (3 * k + 1), q.val ≤ 2 ^ (h - 4) →
      successConstant * Real.exp (-7 * Real.sqrt h) ≤
        thresholdPathProbabilityAt (3 * k) (k - 1) (2 / 3) (h - (b + 4)) q := by
  let h : ℕ := 4 ^ b
  let S : ℕ := 2 ^ b
  let N : ℕ := 2 ^ h
  let Q : ℕ := 2 ^ (h - 4)
  let k : ℕ := 2 ^ (h - 2)
  let i := h - (b + 4)
  let m := 3 * k
  let n := k - 1
  change ∀ q : Fin (m + 1), q.val ≤ Q →
    successConstant * Real.exp (-7 * Real.sqrt (h : ℝ)) ≤ thresholdPathProbabilityAt m n (2 / 3) i q
  intro q hq
  let r := liftedRank q (0 : Fin (n + 1))
  let M := 2 * m
  have hS : 1024 ≤ S := by
    simpa [S] using (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hb)
  have hS' : 64 ≤ S := by omega
  have hhs : h = S ^ 2 := by
    dsimp [h, S]
    rw [← pow_mul, mul_comm b 2, pow_mul]
    rfl
  obtain ⟨hdep, _, hSqrt₀, _⟩ := counterexampleDyadicParameters b (by omega)
  change 5 + S + 9 ≤ i at hdep
  have hh : 4 ≤ h := by dsimp only [i] at hdep; omega
  have hn16 : N = 16 * Q := by
    dsimp only [N, Q]
    conv_lhs => rw [show h = 4 + (h - 4) by omega]
    rw [pow_add]
    rfl
  have hk : k = 4 * Q := by
    dsimp only [k, Q]
    rw [show h - 2 = 2 + (h - 4) by omega, pow_add]
    rfl
  have hkpos : 0 < k := by dsimp [k]; positivity
  have hqpos : 0 < Q := by dsimp [Q]; positivity
  have hn : n + 1 = 4 * Q := by dsimp [n]; omega
  have htotal : m + n + 1 = N := by dsimp [m, n]; omega
  have hN : 8 ≤ m + n + 1 := by omega
  have hSqrt : Real.sqrt (logCost (m + n + 1)) = S := by rw [htotal]; simpa [S] using hSqrt₀
  have hroot_nat : 16 * S * (2 : ℕ) ^ i = N := by
    have hexp : b + 4 + i = h := by dsimp only [i] at *; omega
    calc
      _ = (2 : ℕ) ^ (b + 4) * (2 : ℕ) ^ i := by dsimp only [S]; rw [pow_add]; norm_num; ring
      _ = _ := by rw [← pow_add, hexp]
  have hroot : (16 : ℝ) * (S : ℝ) * (2 : ℝ) ^ i = (m + n + 1 : ℕ) := by
    rw [htotal]
    exact_mod_cast hroot_nat
  have hwidth : M = 24 * S * (2 : ℕ) ^ i := by
    have h1 : 16 * (S * (2 : ℕ) ^ i) = N := by rw [← mul_assoc, hroot_nat]
    rw [mul_assoc]
    dsimp [M, m]
    omega
  have hmN : N ≤ M := by dsimp [M, m]; omega
  have hpowi : (2 : ℕ) ^ i ≤ N := by
    rw [← hroot_nat]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hiM : i ≤ Nat.log2 M := (Nat.le_log2 (by omega : M ≠ 0)).2 (hpowi.trans hmN)
  have hr : r.val ≤ Q := by simpa [r, liftedRank] using hq
  have hprefix := prefix_survival r M Q S i (by omega) hr (htotal.trans hn16) hN hS' hroot hwidth hSqrt
  let T := i - (S + 1) - 4
  have hTv : S + 1 + T = i - 4 := by dsimp [T]; omega
  have hT : T ≤ S ^ 2 := by
    rw [← hhs]
    dsimp [T, i]
    omega
  have hTimeline : 4 + T + S + 1 = i := by dsimp [T]; omega
  have hearly := central_survival r M 4 T (S + 1) S (4 * Q) hN hS' hSqrt hT
  rw [hTv] at hearly
  have hEarly : earlyConstant ≤ averageAt r M (4 + T) (centralWeight S (S + 1) (4 * Q)) := by
    have h := (sub_le_sub (mul_le_mul_of_nonneg_left hprefix (Real.exp_pos _).le) (early_loss_le S hS)).trans hearly
    unfold earlyConstant at *
    linarith
  have hSteer := (mul_le_mul_of_nonneg_left hEarly (by positivity : 0 ≤ (1 / 128 : ℝ) ^ S)).trans
    (steering_survival r M (4 + T) S (4 * Q) hN hS' hSqrt)
  have hSnap := (mul_le_mul_of_nonneg_left hSteer (by norm_num : (0 : ℝ) ≤ 1 / 64)).trans
    (snap_survival r M (4 + T + S) S (4 * Q) hN hS' hSqrt)
  rw [hTimeline, ← hn] at hSnap
  have hFinal := (mul_le_mul_of_nonneg_left hSnap (by norm_num : (0 : ℝ) ≤ 1 / 5)).trans
    (threshold_probability_ge_snapped m n i S q hS' hiM hN hSqrt)
  change successConstant * Real.exp (-7 * Real.sqrt (h : ℝ)) ≤ thresholdPathProbabilityAt m n (2 / 3) i q
  have hSh : Real.sqrt (h : ℝ) = (S : ℝ) := by rw [hhs, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  rw [hSh, neg_mul]
  calc
    _ ≤ successConstant * (1 / 128 : ℝ) ^ S := mul_le_mul_of_nonneg_left (steering_power S) successConstant_pos.le
    _ = (1 / 5 : ℝ) * (1 / 64 * ((1 / 128) ^ S * earlyConstant)) := by unfold successConstant; ring
    _ ≤ _ := hFinal

end OnlineListLabeling.Counterexample

/- Solutions/Disproof_OnlineListLabeling_theorem14_denseBound.lean -/
open OnlineListLabeling OnlineListLabeling.Counterexample

theorem solution :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∃ A : HistoryIndependent m (denseCeiling m ε), A.symmetric ∧
          Realizes A (fun n r => shiftedZenoLaw m n ε r) ∧
          ∀ (n : ℕ) (h : n + 1 ≤ denseCeiling m ε) (r : Fin (n + 1)), n₀ ≤ n + 1 →
            A.insertCost h r ≤ C / ε * logThreeHalves m ∧
            A.deleteCost h r ≤ C / ε * logThreeHalves m) :=
  not_denseBound_of_fixedShiftPathProbability successConstant 7 successConstant_pos 10
    fixedShift_successProbability
