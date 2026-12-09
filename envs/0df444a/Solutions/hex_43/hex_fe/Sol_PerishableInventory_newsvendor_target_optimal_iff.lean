-- Prove2me | solution 1 for PerishableInventory.newsvendor_target_optimal_iff
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T06:06:54.730804+00:00
-- url     : https://prove2.me/submissions/c860ee85-b4da-450b-8ea2-f0dd54385562

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace NewsAux

lemma packing_set_finite (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}.Finite := by
  apply Set.Finite.subset (((Finset.range n).powerset.finite_toSet).image
    (fun J => ∑ i ∈ J, windowSurplus m d y i))
  rintro x ⟨J, hJ, rfl⟩
  refine ⟨J, Finset.mem_coe.2 (Finset.mem_powerset.2 ?_), rfl⟩
  intro i hi
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  have := hJ'.1 i hi
  rw [Finset.mem_range]
  omega

lemma empty_mem (m n : ℕ) : (∅ : Finset ℕ) ∈ windowCollections m n := by
  show (∀ i ∈ (∅ : Finset ℕ), i + m ≤ n) ∧
    ∀ i ∈ (∅ : Finset ℕ), ∀ j ∈ (∅ : Finset ℕ), i < j → i + m ≤ j
  simp

lemma le_packing {m n : ℕ} (hm : 1 ≤ m) (d y : ℕ → ℝ) {J : Finset ℕ}
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J, windowSurplus m d y i ≤ packing m n d y :=
  le_csSup (packing_set_finite m n hm d y).bddAbove ⟨J, hJ, rfl⟩

lemma packing_attained (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    ∃ J ∈ windowCollections m n, packing m n d y = ∑ i ∈ J, windowSurplus m d y i := by
  have hne : {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}.Nonempty :=
    ⟨0, ∅, empty_mem m n, by simp⟩
  exact hne.csSup_mem (packing_set_finite m n hm d y)

lemma pack_nonneg {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    0 ≤ packing m n d (fun _ => s) := by
  have := le_packing hm d (fun _ => s) (empty_mem m n)
  simpa using this

lemma pack_upper {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    packing m n d (fun _ => s) ≤
      ∑ i ∈ Finset.range n, max 0 (windowSurplus m d (fun _ => s) i) := by
  obtain ⟨J, hJ, e⟩ := packing_attained m n hm d (fun _ => s)
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  have hsub : J ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.2 (by have := hJ'.1 i hi; omega)
  rw [e]
  calc ∑ i ∈ J, windowSurplus m d (fun _ => s) i
      ≤ ∑ i ∈ J, max 0 (windowSurplus m d (fun _ => s) i) :=
        Finset.sum_le_sum fun i _ => le_max_right _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_max_left _ _

lemma pack_meas {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} {M : MeasurableSpace Ω} (D : ℕ → Ω → ℝ)
    (hD : ∀ k, Measurable[M] (D k)) (s : ℝ) :
    ∀ n, Measurable[M] (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm (fun k => D k ω)).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => s))
            (packing m (n - m) (fun k => D k ω) (fun _ => s) +
              (s - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; exact (packing_recursion m hm (fun k => D k ω)).2.1 _ n hn
      rw [e]
      exact (ih (n - 1) (by omega)).max ((ih (n - m) (by omega)).add
        (measurable_const.sub (Finset.measurable_sum _ fun j _ => hD _)))

lemma pack_integrable {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (D : ℕ → Ω → ℝ) (hD : ∀ k, Measurable (D k))
    (hDint : ∀ k, Integrable (D k) P) (s : ℝ) (n : ℕ) :
    Integrable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) P := by
  refine Integrable.mono'
    (g := fun ω => ∑ i ∈ Finset.range n, (|s| + ∑ j ∈ Finset.range m, |D (i + j) ω|)) ?_
    (pack_meas hm D hD s n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  · exact integrable_finsetSum _ fun i _ =>
      (integrable_const _).add (integrable_finsetSum _ fun j _ => (hDint _).abs)
  · rw [Real.norm_eq_abs, abs_of_nonneg (pack_nonneg hm _ s n)]
    refine (pack_upper hm _ s n).trans (Finset.sum_le_sum fun i _ => ?_)
    apply max_le (by positivity)
    simp only [windowSurplus]
    have h1 := Finset.abs_sum_le_sum_abs (fun j => D (i + j) ω) (Finset.range m)
    linarith [le_abs_self s, neg_le_abs (∑ j ∈ Finset.range m, D (i + j) ω)]

/-- Packing on n periods only looks at the first n demands. -/
lemma surplus_congr {m n : ℕ} {d d' : ℕ → ℝ} (y : ℕ → ℝ) (h : ∀ k < n, d k = d' k)
    {i : ℕ} (hi : i + m ≤ n) : windowSurplus m d y i = windowSurplus m d' y i := by
  simp only [windowSurplus]
  congr 1
  exact Finset.sum_congr rfl fun j hj => h _ (by rw [Finset.mem_range] at hj; omega)

lemma packing_congr (m n : ℕ) {d d' : ℕ → ℝ} (y : ℕ → ℝ) (h : ∀ k < n, d k = d' k) :
    packing m n d y = packing m n d' y := by
  have key : ∀ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m d y i = ∑ i ∈ J, windowSurplus m d' y i := by
    intro J hJ
    have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
    exact Finset.sum_congr rfl fun i hi => surplus_congr y h (hJ'.1 i hi)
  unfold packing
  congr 1
  ext x
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, key J hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (key J hJ).symm⟩

/-- The demand path of a block of L periods read backward. -/
def rev (L : ℕ) (d : ℕ → ℝ) : ℕ → ℝ := fun k => d (L - 1 - k)

lemma reflect_mem {m n : ℕ} {J : Finset ℕ} (hJ : J ∈ windowCollections m n) :
    J.image (fun i => n - m - i) ∈ windowCollections m n := by
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  show (∀ i ∈ J.image (fun i => n - m - i), i + m ≤ n) ∧
    ∀ i ∈ J.image (fun i => n - m - i), ∀ j ∈ J.image (fun i => n - m - i), i < j → i + m ≤ j
  constructor
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    have := hJ'.1 a ha
    omega
  · intro i hi j hj hij
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    have h1 := hJ'.1 a ha
    have h2 := hJ'.1 b hb
    have hba : b < a := by omega
    have := hJ'.2 b hb a ha hba
    omega

lemma reflect_sum {m n : ℕ} (d : ℕ → ℝ) (s : ℝ) {J : Finset ℕ}
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J.image (fun i => n - m - i), windowSurplus m d (fun _ => s) i =
      ∑ i ∈ J, windowSurplus m (rev n d) (fun _ => s) i := by
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := hJ'.1 i hi
    simp only [windowSurplus]
    congr 1
    rw [← Finset.sum_range_reflect (fun j => rev n d (i + j)) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    show d (n - m - i + j) = d (n - 1 - (i + (m - 1 - j)))
    congr 1
    omega
  · intro a ha b hb hab
    have h1 := hJ'.1 a ha
    have h2 := hJ'.1 b hb
    simp only at hab
    omega

/-- Packing a block forward or backward gives the same value. -/
lemma packing_reverse (m n : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) :
    packing m n (rev n d) (fun _ => s) = packing m n d (fun _ => s) := by
  apply le_antisymm
  · obtain ⟨J, hJ, e⟩ := packing_attained m n hm (rev n d) (fun _ => s)
    rw [e, ← reflect_sum d s hJ]
    exact le_packing hm d _ (reflect_mem hJ)
  · obtain ⟨J, hJ, e⟩ := packing_attained m n hm d (fun _ => s)
    have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
    have h1 := reflect_sum (rev n d) s hJ
    have h2 : ∑ i ∈ J, windowSurplus m (rev n (rev n d)) (fun _ => s) i =
        ∑ i ∈ J, windowSurplus m d (fun _ => s) i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      refine surplus_congr _ (fun k hk => ?_) (hJ'.1 i hi)
      show d (n - 1 - (n - 1 - k)) = d k
      congr 1
      omega
    rw [e, ← h2, ← h1]
    exact le_packing hm _ _ (reflect_mem hJ)

/-- R_t: the gain from admitting a window that starts at t, computed backward from the end
of a block of L periods. -/
noncomputable def gain (m L : ℕ) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) : ℝ :=
  packing m (L - t) (rev L d) (fun _ => s) - packing m (L - (t + 1)) (rev L d) (fun _ => s)

lemma gain_nonneg (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) :
    0 ≤ gain m L d s t := by
  unfold gain
  rcases Nat.lt_or_ge (L - t) m with h | h
  · rw [(packing_recursion m hm (rev L d)).1 _ (L - t) h,
      (packing_recursion m hm (rev L d)).1 _ (L - (t + 1)) (by omega)]
    simp
  · have e := (packing_recursion m hm (rev L d)).2.1 (fun _ => s) (L - t) h
    have e2 : L - t - 1 = L - (t + 1) := by omega
    rw [e2] at e
    rw [e]
    linarith [le_max_left (packing m (L - (t + 1)) (rev L d) (fun _ => s))
      (packing m (L - t - m) (rev L d) (fun _ => s) +
        windowSurplus m (rev L d) (fun _ => s) (L - t - m))]

/-- A positive gain at t comes from a complete window starting at t, and the gains over
that window add up to its surplus. -/
lemma gain_window (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (t : ℕ)
    (hpos : 0 < gain m L d s t) :
    t + m ≤ L ∧ ∑ j ∈ Finset.range m, gain m L d s (t + j) =
      s - ∑ j ∈ Finset.range m, d (t + j) := by
  have hlt : m ≤ L - t := by
    by_contra hcon
    rw [not_le] at hcon
    have h0 : gain m L d s t = 0 := by
      unfold gain
      rw [(packing_recursion m hm (rev L d)).1 _ (L - t) hcon,
        (packing_recursion m hm (rev L d)).1 _ (L - (t + 1)) (by omega), sub_zero]
    linarith
  refine ⟨by omega, ?_⟩
  have e := (packing_recursion m hm (rev L d)).2.1 (fun _ => s) (L - t) hlt
  have e2 : L - t - 1 = L - (t + 1) := by omega
  rw [e2] at e
  have hgt : packing m (L - (t + 1)) (rev L d) (fun _ => s) <
      packing m (L - t) (rev L d) (fun _ => s) := by
    have h0 : 0 < packing m (L - t) (rev L d) (fun _ => s) -
        packing m (L - (t + 1)) (rev L d) (fun _ => s) := hpos
    linarith
  have e3 : packing m (L - t) (rev L d) (fun _ => s) =
      packing m (L - t - m) (rev L d) (fun _ => s) +
        windowSurplus m (rev L d) (fun _ => s) (L - t - m) := by
    rw [e] at hgt ⊢
    rcases le_total (packing m (L - (t + 1)) (rev L d) (fun _ => s))
        (packing m (L - t - m) (rev L d) (fun _ => s) +
          windowSurplus m (rev L d) (fun _ => s) (L - t - m)) with h | h
    · exact max_eq_right h
    · exfalso
      rw [max_eq_left h] at hgt
      exact lt_irrefl _ hgt
  have htel : ∑ j ∈ Finset.range m, gain m L d s (t + j) =
      packing m (L - t) (rev L d) (fun _ => s) - packing m (L - (t + m)) (rev L d) (fun _ => s) := by
    have h1 := Finset.sum_range_sub' (fun j => packing m (L - (t + j)) (rev L d) (fun _ => s)) m
    simp only [add_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gain, Nat.add_assoc]
  have e5 : ∑ j ∈ Finset.range m, rev L d (L - t - m + j) = ∑ j ∈ Finset.range m, d (t + j) := by
    rw [← Finset.sum_range_reflect (fun j => d (t + j)) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    show d (L - 1 - (L - t - m + j)) = d (t + (m - 1 - j))
    congr 1
    omega
  rw [htel, e3]
  have e4 : L - (t + m) = L - t - m := by omega
  rw [e4]
  simp only [windowSurplus]
  rw [e5]
  ring

/-- The gains of a block add up to its packing value. -/
lemma gain_sum (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) :
    ∑ t ∈ Finset.range L, gain m L d s t = packing m L d (fun _ => s) := by
  have h1 := Finset.sum_range_sub' (fun t => packing m (L - t) (rev L d) (fun _ => s)) L
  simp only [Nat.sub_zero, Nat.sub_self] at h1
  unfold gain
  rw [h1, (packing_recursion m hm (rev L d)).1 (fun _ => s) 0 (by omega), sub_zero,
    packing_reverse m L hm d s]

/-- The gain at t only depends on demand from t on. -/
lemma gain_future (m L : ℕ) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) :
    gain m L d s t = packing m (L - t) (fun k => d (t + (L - 1 - t - k))) (fun _ => s) -
      packing m (L - (t + 1)) (fun k => d (t + (L - 1 - t - k))) (fun _ => s) := by
  unfold gain
  congr 1
  · exact packing_congr m _ _ fun k hk => by
      show d (L - 1 - k) = d (t + (L - 1 - t - k))
      congr 1
      omega
  · exact packing_congr m _ _ fun k hk => by
      show d (L - 1 - k) = d (t + (L - 1 - t - k))
      congr 1
      omega

noncomputable def ind (s y : ℝ) : ℝ := if s ≤ y then 1 else 0

lemma measurable_ind (s : ℝ) : Measurable (ind s) := by
  show Measurable (fun y : ℝ => if s ≤ y then (1 : ℝ) else 0)
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Greedy covering: on dates with stock at least s, positive gains are paid for by expiry. -/
lemma greedy (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (Y E : ℕ → ℝ)
    (hE : ∀ t, 0 ≤ E t)
    (hwin : ∀ t, t + m ≤ L →
      Y t - ∑ j ∈ Finset.range m, d (t + j) ≤ ∑ j ∈ Finset.range m, E (t + j)) :
    ∀ a, ∑ t ∈ Finset.Ico a L, ind s (Y t) * gain m L d s t ≤ ∑ t ∈ Finset.Ico a L, E t := by
  suffices H : ∀ k a, L - a ≤ k →
      ∑ t ∈ Finset.Ico a L, ind s (Y t) * gain m L d s t ≤ ∑ t ∈ Finset.Ico a L, E t from
    fun a => H _ a le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha
    rcases le_or_gt L a with haL | haL
    · rw [Finset.Ico_eq_empty_of_le haL]
      simp
    · by_cases hc : s ≤ Y a ∧ 0 < gain m L d s a
      · obtain ⟨htm, hsum⟩ := gain_window m L hm d s a hc.2
        have h1 : a ≤ a + m := by omega
        rw [← Finset.sum_Ico_consecutive _ h1 htm, ← Finset.sum_Ico_consecutive _ h1 htm]
        have hA : ∑ t ∈ Finset.Ico a (a + m), ind s (Y t) * gain m L d s t ≤
            ∑ t ∈ Finset.Ico a (a + m), gain m L d s t :=
          Finset.sum_le_sum fun t _ => by
            have := gain_nonneg m L hm d s t
            unfold ind
            split_ifs
            · rw [one_mul]
            · rw [zero_mul]; exact this
        have hB : ∑ t ∈ Finset.Ico a (a + m), gain m L d s t =
            s - ∑ j ∈ Finset.range m, d (a + j) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          exact hsum
        have hC : ∑ t ∈ Finset.Ico a (a + m), E t = ∑ j ∈ Finset.range m, E (a + j) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        have hW := hwin a htm
        have hrest := ih (L - (a + m)) (by omega) (a + m) le_rfl
        rw [hC]
        linarith [hc.1]
      · have hskip : ind s (Y a) * gain m L d s a ≤ E a := by
          unfold ind
          split_ifs with hYa
          · have h0 : gain m L d s a = 0 := by
              rcases (gain_nonneg m L hm d s a).lt_or_eq with h | h
              · exact absurd ⟨hYa, h⟩ hc
              · exact h.symm
            rw [h0, mul_zero]; exact hE a
          · rw [zero_mul]; exact hE a
        rw [Finset.sum_eq_sum_Ico_succ_bot haL, Finset.sum_eq_sum_Ico_succ_bot haL]
        have hrest := ih (L - (a + 1)) (by omega) (a + 1) le_rfl
        linarith

lemma postOrder_nonneg {m : ℕ} {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (r : ℝ) (k : ℕ) :
    0 ≤ postOrder m x r k := by
  by_cases hk : k = m - 1
  · simp only [postOrder, if_pos hk]
    exact add_nonneg (hx k) (le_max_left _ _)
  · simp only [postOrder, if_neg hk]
    exact hx k

lemma leftover_nonneg {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) (dd : ℝ) (k : ℕ) :
    0 ≤ leftover v dd k :=
  le_min (hv k) (le_max_left _ _)

lemma postOrder_of_ne {m : ℕ} (x : ℕ → ℝ) (r : ℝ) {k : ℕ} (hk : k ≠ m - 1) :
    postOrder m x r k = x k := by
  simp only [postOrder, if_neg hk]

lemma ageStock_of_lt {m : ℕ} (v : ℕ → ℝ) (dd : ℝ) {k : ℕ} (hk : k + 1 < m) :
    ageStock m v dd k = leftover v dd (k + 1) := by
  simp only [ageStock, if_pos hk]

/-- Units left in the oldest buckets after FIFO service. -/
lemma sum_leftover {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) {dd : ℝ} (hd : 0 ≤ dd) (K : ℕ) :
    ∑ k ∈ Finset.range K, leftover v dd k = max 0 (∑ k ∈ Finset.range K, v k - dd) := by
  induction K with
  | zero => simp [hd]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [leftover, Finset.sum_range_succ]
    have hvK := hv K
    rcases le_or_gt dd (∑ k ∈ Finset.range K, v k) with h1 | h1
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ ∑ k ∈ Finset.range K, v k - dd),
        max_eq_right (by linarith : (0 : ℝ) ≤ ∑ k ∈ Finset.range K, v k + v K - dd),
        min_eq_left (by linarith : v K ≤ ∑ k ∈ Finset.range K, v k + v K - dd)]
      ring
    · rcases le_or_gt dd (∑ k ∈ Finset.range K, v k + v K) with h2 | h2
      · rw [max_eq_left (by linarith : ∑ k ∈ Finset.range K, v k - dd ≤ 0),
          max_eq_right (by linarith : (0 : ℝ) ≤ ∑ k ∈ Finset.range K, v k + v K - dd),
          min_eq_right (by linarith : ∑ k ∈ Finset.range K, v k + v K - dd ≤ v K)]
        ring
      · rw [max_eq_left (by linarith : ∑ k ∈ Finset.range K, v k - dd ≤ 0),
          max_eq_left (by linarith : ∑ k ∈ Finset.range K, v k + v K - dd ≤ 0),
          min_eq_right hvK]
        ring

/-- The units on hand after ordering in a period that do not sell during their lifetime
window expire inside it. -/
lemma window_core (m : ℕ) (x : ℕ → ℕ → ℝ) (y d : ℕ → ℝ)
    (hx : ∀ i k, 0 ≤ x i k) (hd : ∀ i, 0 ≤ d i)
    (hdyn : ∀ i, x (i + 1) = ageStock m (postOrder m (x i) (y i)) (d i)) :
    ∑ k ∈ Finset.range m, postOrder m (x 0) (y 0) k - ∑ i ∈ Finset.range m, d i ≤
      ∑ i ∈ Finset.range m, leftover (postOrder m (x i) (y i)) (d i) 0 := by
  have hstep : ∀ i, i < m →
      ∑ k ∈ Finset.range (m - i), postOrder m (x i) (y i) k - d i ≤
        leftover (postOrder m (x i) (y i)) (d i) 0 +
          ∑ k ∈ Finset.range (m - (i + 1)), postOrder m (x (i + 1)) (y (i + 1)) k := by
    intro i hi
    obtain ⟨n, hn⟩ : ∃ n, m - i = n + 1 := ⟨m - i - 1, by omega⟩
    have hn' : m - (i + 1) = n := by omega
    rw [hn, hn', hdyn i]
    have e : ∑ k ∈ Finset.range n,
        postOrder m (ageStock m (postOrder m (x i) (y i)) (d i)) (y (i + 1)) k =
          ∑ k ∈ Finset.range n, leftover (postOrder m (x i) (y i)) (d i) (k + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [postOrder_of_ne _ _ (show k ≠ m - 1 by omega),
        ageStock_of_lt _ _ (show k + 1 < m by omega)]
    rw [e]
    have hsum := sum_leftover (postOrder_nonneg (m := m) (hx i) (y i)) (hd i) (n + 1)
    rw [Finset.sum_range_succ'] at hsum
    have hmax := le_max_right 0 (∑ k ∈ Finset.range (n + 1), postOrder m (x i) (y i) k - d i)
    linarith
  have hind : ∀ n, n ≤ m →
      ∑ k ∈ Finset.range m, postOrder m (x 0) (y 0) k - ∑ i ∈ Finset.range n, d i ≤
        ∑ i ∈ Finset.range n, leftover (postOrder m (x i) (y i)) (d i) 0 +
          ∑ k ∈ Finset.range (m - n), postOrder m (x n) (y n) k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep n (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have h := hind m le_rfl
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero] at h
  exact h

lemma meas_postOrder {Ω : Type*} {M : MeasurableSpace Ω} (m : ℕ) {X : Ω → ℕ → ℝ} {r : Ω → ℝ}
    (hX : ∀ j, Measurable[M] (fun ω => X ω j)) (hr : Measurable[M] r) (k : ℕ) :
    Measurable[M] (fun ω => postOrder m (X ω) (r ω) k) := by
  by_cases hk : k = m - 1
  · simp only [postOrder, if_pos hk]
    exact (hX k).add (measurable_const.max
      (hr.sub (Finset.measurable_sum (Finset.range m) (fun j _ => hX j))))
  · simp only [postOrder, if_neg hk]
    exact hX k

lemma meas_leftover {Ω : Type*} {M : MeasurableSpace Ω} {V : Ω → ℕ → ℝ} {D : Ω → ℝ}
    (hV : ∀ j, Measurable[M] (fun ω => V ω j)) (hD : Measurable[M] D) (k : ℕ) :
    Measurable[M] (fun ω => leftover (V ω) (D ω) k) := by
  simp only [leftover]
  exact (hV k).min (measurable_const.max
    ((Finset.measurable_sum (Finset.range (k + 1)) (fun j _ => hV j)).sub hD))

lemma preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    by_cases hk : k + 1 < m
    · simp only [preInv, ageStock, if_pos hk]
      exact leftover_nonneg (postOrder_nonneg ih _) _ _
    · simp only [preInv, ageStock, if_neg hk]
      exact le_refl 0

lemma stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg fun k _ => postOrder_nonneg (preInv_nonneg m d y t) _ k

lemma expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t :=
  leftover_nonneg (postOrder_nonneg (preInv_nonneg m d y t) _) _ _

lemma meas_preInv {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m : ℕ) :
    ∀ t k, Measurable[S.𝓕 t]
      (fun ω => preInv m (fun j => S.D j ω) (fun j => π.y j ω) t k) := by
  intro t
  induction t with
  | zero =>
    intro k
    simp only [preInv]
    exact measurable_const
  | succ t ih =>
    intro k
    have hle : S.𝓕 t ≤ S.𝓕 (t + 1) := S.𝓕.mono (Nat.le_succ t)
    by_cases hk : k + 1 < m
    · simp only [preInv, ageStock, if_pos hk]
      have hX : ∀ i, Measurable[S.𝓕 (t + 1)]
          (fun ω => preInv m (fun j => S.D j ω) (fun j => π.y j ω) t i) :=
        fun i => (ih i).mono hle le_rfl
      have hy : Measurable[S.𝓕 (t + 1)] (fun ω => π.y t ω) := (π.adapted t).mono hle le_rfl
      have hV : ∀ j, Measurable[S.𝓕 (t + 1)] (fun ω =>
          postOrder m (preInv m (fun j => S.D j ω) (fun j => π.y j ω) t) (π.y t ω) j) :=
        fun j => meas_postOrder m hX hy j
      exact meas_leftover hV (S.meas t) (k + 1)
    · simp only [preInv, ageStock, if_neg hk]
      exact measurable_const

lemma meas_stock {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m t : ℕ) :
    Measurable[S.𝓕 t]
      (fun ω => stockAfterOrder m (fun j => S.D j ω) (fun j => π.y j ω) t) := by
  simp only [stockAfterOrder, postInv]
  exact Finset.measurable_sum (Finset.range m)
    (fun k _ => meas_postOrder m (meas_preInv S π m t) (π.adapted t) k)

lemma demand_meas {μ : Measure ℝ} (S : DemandEnv μ) (k : ℕ) : Measurable (S.D k) :=
  (S.meas k).mono (S.𝓕.le (k + 1)) le_rfl

lemma demand_iIndep {μ : Measure ℝ} (S : DemandEnv μ) : iIndepFun S.D S.P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro sets _; simp
  | insert n s hlt ih =>
    intro sets hsets
    have hns : n ∉ s := fun hn => lt_irrefl n (hlt n hn)
    rw [Finset.set_biInter_insert, Finset.prod_insert hns]
    have hB : MeasurableSet[S.𝓕 n] (⋂ i ∈ s, S.D i ⁻¹' sets i) := by
      refine Finset.measurableSet_biInter s fun i hi => ?_
      have hi' := hlt i hi
      exact ((S.meas i).mono (S.𝓕.mono (show i + 1 ≤ n by omega)) le_rfl)
        (hsets i (Finset.mem_insert_of_mem hi))
    have hA : MeasurableSet[MeasurableSpace.comap (S.D n) inferInstance] (S.D n ⁻¹' sets n) :=
      MeasurableSpace.measurableSet_comap.2 ⟨sets n, hsets n (Finset.mem_insert_self n s), rfl⟩
    rw [(Indep_iff _ _ _).1 (S.indep n) _ _ hA hB,
      ih (fun i hi => hsets i (Finset.mem_insert_of_mem hi))]

lemma demand_law_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k : ℕ) :
    S.P.map (fun ω (t : ℕ) => S.D (t + k) ω) = Measure.infinitePi (fun _ : ℕ => μ) := by
  have hind : iIndepFun (fun t => S.D (t + k)) S.P :=
    (demand_iIndep S).precomp (g := fun t => t + k) (fun a b hab => by simpa using hab)
  refine (hind.map_fun_eq_infinitePi_map (fun t => demand_meas S (t + k))).trans ?_
  congr 1
  funext t
  exact S.law (t + k)

lemma demand_ae_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  have e : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω
    simp
  rw [e, ← Measure.map_apply (demand_meas S t) measurableSet_Iio, S.law t, hμ]

/-- Demand from period i on, prefixed by a variable known at period i. -/
noncomputable def augSeq {μ : Measure ℝ} (S : DemandEnv μ) (i : ℕ) (Y : S.Ω → ℝ) :
    ℕ → S.Ω → ℝ
  | 0 => Y
  | k + 1 => S.D (i + k)

lemma augSeq_iIndep {μ : Measure ℝ} (S : DemandEnv μ) (i : ℕ) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 i] Y) : iIndepFun (augSeq S i Y) S.P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro sets _; simp
  | insert n s hlt ih =>
    intro sets hsets
    have hns : n ∉ s := fun hn => lt_irrefl n (hlt n hn)
    rw [Finset.set_biInter_insert, Finset.prod_insert hns]
    cases n with
    | zero =>
      have hs : s = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x hx => absurd (hlt x hx) (Nat.not_lt_zero x)
      subst hs
      simp
    | succ k =>
      have hB : MeasurableSet[S.𝓕 (i + k)] (⋂ j ∈ s, augSeq S i Y j ⁻¹' sets j) := by
        refine Finset.measurableSet_biInter s fun j hj => ?_
        have hj' := hlt j hj
        have hmj : Measurable[S.𝓕 (i + k)] (augSeq S i Y j) := by
          cases j with
          | zero => exact hY.mono (S.𝓕.mono (by omega)) le_rfl
          | succ l => exact (S.meas (i + l)).mono (S.𝓕.mono (by omega)) le_rfl
        exact hmj (hsets j (Finset.mem_insert_of_mem hj))
      have hA : MeasurableSet[MeasurableSpace.comap (S.D (i + k)) inferInstance]
          (augSeq S i Y (k + 1) ⁻¹' sets (k + 1)) :=
        MeasurableSpace.measurableSet_comap.2
          ⟨sets (k + 1), hsets (k + 1) (Finset.mem_insert_self _ s), rfl⟩
      rw [(Indep_iff _ _ _).1 (S.indep (i + k)) _ _ hA hB,
        ih (fun j hj => hsets j (Finset.mem_insert_of_mem hj))]

noncomputable def lossAt (h p s x : ℝ) : ℝ := h * max 0 (s - x) + p * max 0 (x - s)

lemma lossAt_nonneg {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (s x : ℝ) : 0 ≤ lossAt h p s x :=
  add_nonneg (mul_nonneg hh (le_max_left _ _)) (mul_nonneg hp (le_max_left _ _))

lemma lossAt_meas2 (h p : ℝ) : Measurable (fun q : ℝ × ℝ => lossAt h p q.1 q.2) := by
  unfold lossAt
  fun_prop

lemma loss_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a : ℝ) :
    Integrable (fun x => h * max 0 (a - x) + p * max 0 (x - a)) μ := by
  have hm : Measurable (fun x : ℝ => h * max 0 (a - x) + p * max 0 (x - a)) := by
    fun_prop
  have hg : Integrable (fun x : ℝ => (h + p) * (|a| + |x|)) μ :=
    ((integrable_const |a|).add hint.abs).const_mul (h + p)
  refine Integrable.mono' hg hm.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  have h1 : max 0 (a - x) ≤ |a| + |x| :=
    max_le (by positivity) (by linarith [le_abs_self a, neg_le_abs x])
  have h2 : max 0 (x - a) ≤ |a| + |x| :=
    max_le (by positivity) (by linarith [le_abs_self x, neg_le_abs a])
  have hnn : 0 ≤ h * max 0 (a - x) + p * max 0 (x - a) := lossAt_nonneg hh hp a x
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  nlinarith [mul_le_mul_of_nonneg_left h1 hh, mul_le_mul_of_nonneg_left h2 hp]

lemma sub_ge_Iic {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a z x : ℝ) :
    (a - z) * ((h + p) * (Set.Iic z).indicator 1 x - p) ≤
      (h * max 0 (a - x) + p * max 0 (x - a)) - (h * max 0 (z - x) + p * max 0 (x - z)) := by
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  by_cases hx : x ≤ z
  · rw [if_pos hx, max_eq_right (by linarith : (0:ℝ) ≤ z - x),
      max_eq_left (by linarith : x - z ≤ 0)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
  · rw [if_neg hx]
    push_neg at hx
    rw [max_eq_left (by linarith : z - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - z)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith

lemma sub_ge_Iio {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a z x : ℝ) :
    (a - z) * ((h + p) * (Set.Iio z).indicator 1 x - p) ≤
      (h * max 0 (a - x) + p * max 0 (x - a)) - (h * max 0 (z - x) + p * max 0 (x - z)) := by
  simp only [Set.indicator_apply, Set.mem_Iio, Pi.one_apply]
  by_cases hx : x < z
  · rw [if_pos hx, max_eq_right (by linarith : (0:ℝ) ≤ z - x),
      max_eq_left (by linarith : x - z ≤ 0)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
  · rw [if_neg hx]
    push_neg at hx
    rw [max_eq_left (by linarith : z - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - z)]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ a - x), max_eq_left (by linarith : x - a ≤ 0)]
      nlinarith [mul_nonneg (add_nonneg hh hp) (sub_nonneg.2 hxa)]
    · rw [max_eq_left (by linarith : a - x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ x - a)]
      nlinarith

lemma mismatch_sub_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (a z : ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hpt : ∀ x, (a - z) * ((h + p) * s.indicator 1 x - p) ≤
      (h * max 0 (a - x) + p * max 0 (x - a)) - (h * max 0 (z - x) + p * max 0 (x - z))) :
    (a - z) * ((h + p) * μ.real s - p) ≤ mismatch μ h p a - mismatch μ h p z := by
  have hia := loss_integrable μ hint hh hp a
  have hiz := loss_integrable μ hint hh hp z
  have hI : Integrable (s.indicator (1 : ℝ → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hs
  have hL : Integrable (fun x => (a - z) * ((h + p) * s.indicator 1 x - p)) μ :=
    ((hI.const_mul (h + p)).sub (integrable_const p)).const_mul (a - z)
  have h2 : ∫ x, (a - z) * ((h + p) * s.indicator 1 x - p) ∂μ =
      (a - z) * ((h + p) * μ.real s - p) := by
    rw [integral_const_mul, integral_sub (hI.const_mul (h + p)) (integrable_const p),
      integral_const_mul, integral_indicator_one hs, integral_const]
    simp
  have h1' : ∫ x, (a - z) * ((h + p) * s.indicator 1 x - p) ∂μ ≤
      ∫ x, ((h * max 0 (a - x) + p * max 0 (x - a)) -
        (h * max 0 (z - x) + p * max 0 (x - z))) ∂μ :=
    integral_mono hL (hia.sub hiz) hpt
  calc (a - z) * ((h + p) * μ.real s - p)
      = ∫ x, (a - z) * ((h + p) * s.indicator 1 x - p) ∂μ := h2.symm
    _ ≤ ∫ x, ((h * max 0 (a - x) + p * max 0 (x - a)) -
        (h * max 0 (z - x) + p * max 0 (x - z))) ∂μ := h1'
    _ = mismatch μ h p a - mismatch μ h p z := integral_sub hia hiz

lemma nvTarget_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    0 ≤ nvTarget μ h p ∧ p / (p + h) ≤ μ.real (Set.Iic (nvTarget μ h p)) ∧
      μ.real (Set.Iio (nvTarget μ h p)) ≤ p / (p + h) := by
  set q := p / (p + h) with hq
  have hq0 : 0 < q := div_pos hp (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set A : Set ℝ := {y : ℝ | 0 ≤ y ∧ q ≤ (μ (Set.Iic y)).toReal} with hA
  have hz : nvTarget μ h p = sInf A := rfl
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hAne : A.Nonempty := by
    have h1 : ∀ᶠ y in atTop, q < cdf μ y := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hq1)
    obtain ⟨y, hy1, hy2⟩ := (h1.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨y, hy2, by rw [hcdf]; exact hy1.le⟩
  have hAbdd : BddBelow A := ⟨0, fun y hy => hy.1⟩
  have hz0 : 0 ≤ sInf A := le_csInf hAne (fun y hy => hy.1)
  refine ⟨by rw [hz]; exact hz0, ?_, ?_⟩
  · rw [hz, ← cdf_eq_real]
    have hcont : ContinuousWithinAt (cdf μ) (Set.Ioi (sInf A)) (sInf A) :=
      ((cdf μ).right_continuous (sInf A)).mono Set.Ioi_subset_Ici_self
    refine ge_of_tendsto hcont.tendsto (eventually_nhdsWithin_of_forall fun y hy => ?_)
    obtain ⟨a, haA, hay⟩ := exists_lt_of_csInf_lt hAne (show sInf A < y from hy)
    have h1 : q ≤ cdf μ a := by rw [← hcdf]; exact haA.2
    exact h1.trans ((cdf μ).mono hay.le)
  · rw [hz]
    set z := sInf A
    have hle : ∀ y < z, μ (Set.Iic y) ≤ ENNReal.ofReal q := by
      intro y hy
      by_cases hy0 : y < 0
      · calc μ (Set.Iic y) ≤ μ (Set.Iio 0) := measure_mono (fun x hx => lt_of_le_of_lt hx hy0)
          _ = 0 := hμ
          _ ≤ ENNReal.ofReal q := zero_le
      · push_neg at hy0
        have hnot : y ∉ A := fun hyA => absurd (csInf_le hAbdd hyA) (not_le.2 hy)
        have hlt : (μ (Set.Iic y)).toReal < q := by
          by_contra hc
          exact hnot ⟨hy0, not_lt.1 hc⟩
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq0.le).2 hlt.le
    have hU : Set.Iio z = ⋃ n : ℕ, Set.Iic (z - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone (fun n : ℕ => Set.Iic (z - 1 / ((n : ℝ) + 1))) := by
      intro n k hnk
      have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact Set.Iic_subset_Iic.2 (by linarith)
    have hbound : μ (Set.Iio z) ≤ ENNReal.ofReal q := by
      rw [hU, hmono.measure_iUnion]
      refine iSup_le fun n => hle _ ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hq0.le hbound

lemma nvCost_le_mismatch (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (a : ℝ) :
    nvCost μ h p ≤ mismatch μ h p a := by
  obtain ⟨_, hR, hL⟩ := nvTarget_spec μ hμ hh hp
  set z := nvTarget μ h p
  have hph : 0 < p + h := by linarith
  show mismatch μ h p z ≤ mismatch μ h p a
  rcases le_total z a with hza | haz
  · have h1 := mismatch_sub_ge μ hint hh.le hp.le a z (Set.Iic z) measurableSet_Iic
      (sub_ge_Iic hh.le hp.le a z)
    have h2 : 0 ≤ (h + p) * μ.real (Set.Iic z) - p := by
      have := (div_le_iff₀ hph).1 hR
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hza) h2]
  · have h1 := mismatch_sub_ge μ hint hh.le hp.le a z (Set.Iio z) measurableSet_Iio
      (sub_ge_Iio hh.le hp.le a z)
    have h2 : (h + p) * μ.real (Set.Iio z) - p ≤ 0 := by
      have := (le_div_iff₀ hph).1 hL
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 haz) (neg_nonneg.2 h2)]

lemma nvCost_nonneg (μ : Measure ℝ) {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) : 0 ≤ nvCost μ h p := by
  unfold nvCost mismatch
  exact integral_nonneg fun x => lossAt_nonneg hh hp _ x

lemma mismatch_lintegral (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (y : ℝ) :
    ∫⁻ x, ENNReal.ofReal (lossAt h p y x) ∂μ = ENNReal.ofReal (mismatch μ h p y) :=
  (ofReal_integral_eq_lintegral_ofReal (loss_integrable μ hint hh hp y)
    (ae_of_all _ fun x => lossAt_nonneg hh hp y x)).symm

lemma lintegral_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y X : Ω → ℝ} (hY : Measurable Y) (hX : Measurable X) (hind : IndepFun Y X P)
    (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, G (Y ω, X ω) ∂P = ∫⁻ ω, (∫⁻ x, G (Y ω, x) ∂(P.map X)) ∂P := by
  have hlaw : P.map (fun ω => (Y ω, X ω)) = (P.map Y).prod (P.map X) :=
    hind.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable
  rw [← lintegral_map hG (hY.prodMk hX), hlaw, lintegral_prod _ hG.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' (ν := P.map X) hG) hY]

lemma sum_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ≥0∞)
    (s : Finset ℕ) :
    ∑ t ∈ s, ∫⁻ ω, f t ω ∂P ≤ ∫⁻ ω, ∑ t ∈ s, f t ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc ∫⁻ ω, f a ω ∂P + ∑ t ∈ s, ∫⁻ ω, f t ω ∂P
        ≤ ∫⁻ ω, f a ω ∂P + ∫⁻ ω, ∑ t ∈ s, f t ω ∂P := by gcongr
      _ ≤ ∫⁻ ω, (f a ω + ∑ t ∈ s, f t ω) ∂P := le_lintegral_add _ _
      _ = ∫⁻ ω, ∑ t ∈ insert a s, f t ω ∂P := by simp [Finset.sum_insert ha]


lemma demand_integrable {μ : Measure ℝ} (hint : Integrable id μ) (S : DemandEnv μ) (k : ℕ) :
    Integrable (S.D k) S.P := by
  have h1 : Integrable id (S.P.map (S.D k)) := by rw [S.law k]; exact hint
  exact h1.comp_measurable (demand_meas S k)

/-- The units on hand after ordering in period t that do not sell during their lifetime window
expire inside it, for any policy started from an empty store. -/
lemma window_env (m : ℕ) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (t : ℕ) :
    stockAfterOrder m d y t - ∑ j ∈ Finset.range m, d (t + j) ≤
      ∑ j ∈ Finset.range m, expiry m d y (t + j) := by
  have h := window_core m (fun i => preInv m d y (t + i)) (fun i => y (t + i))
    (fun i => d (t + i)) (fun i k => preInv_nonneg m d y _ k) (fun i => hd _) (fun i => rfl)
  simp only [add_zero] at h
  exact h


lemma gain_meas (m L : ℕ) (hm : 1 ≤ m) (s : ℝ) (j : ℕ) :
    Measurable (fun c : ℕ → ℝ => gain m L c s j) :=
  (pack_meas hm (fun k (c : ℕ → ℝ) => c (L - 1 - k)) (fun k => measurable_pi_apply _) s
    (L - j)).sub
    (pack_meas hm (fun k (c : ℕ → ℝ) => c (L - 1 - k)) (fun k => measurable_pi_apply _) s
      (L - (j + 1)))

/-- A function of a variable known at period i is independent of anything determined by the
demands of periods i, i + 1, …. -/
lemma indep_future_env {μ : Measure ℝ} (S : DemandEnv μ) (i : ℕ) (Y : S.Ω → ℝ)
    (hY : Measurable[S.𝓕 i] Y) {β : Type*} [MeasurableSpace β] {f : ℝ → β}
    (hf : Measurable f) {γ : Type*} [MeasurableSpace γ] {G : S.Ω → γ}
    (hG : ∀ M : MeasurableSpace S.Ω, (∀ j : ℕ, Measurable[M] (S.D (i + j))) → Measurable[M] G) :
    IndepFun (fun ω => f (Y ω)) G S.P := by
  have hAm : ∀ k, Measurable (augSeq S i Y k) := by
    intro k
    cases k with
    | zero => exact hY.mono (S.𝓕.le _) le_rfl
    | succ l => exact demand_meas S _
  have hind := indep_iSup_of_disjoint (fun k => (hAm k).comap_le) (augSeq_iIndep S i Y hY).iIndep
    (S := ({0} : Set ℕ)) (T := {k : ℕ | 1 ≤ k}) (Set.disjoint_left.2 fun a ha hb => by
      rw [Set.mem_singleton_iff] at ha
      rw [Set.mem_setOf_eq] at hb
      omega)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) ?_
  · have hle : MeasurableSpace.comap (augSeq S i Y 0) inferInstance ≤
        ⨆ k ∈ ({0} : Set ℕ), MeasurableSpace.comap (augSeq S i Y k) inferInstance :=
      le_iSup₂ (f := fun k (_ : k ∈ ({0} : Set ℕ)) =>
        MeasurableSpace.comap (augSeq S i Y k) inferInstance) 0 rfl
    refine le_trans ?_ hle
    exact (hf.comp (comap_measurable (augSeq S i Y 0))).comap_le
  · apply Measurable.comap_le
    apply hG
    intro j
    have hle : MeasurableSpace.comap (augSeq S i Y (j + 1)) inferInstance ≤
        ⨆ k ∈ {k : ℕ | 1 ≤ k}, MeasurableSpace.comap (augSeq S i Y k) inferInstance :=
      le_iSup₂ (f := fun k (_ : k ∈ {k : ℕ | 1 ≤ k}) =>
        MeasurableSpace.comap (augSeq S i Y k) inferInstance) (j + 1) (by simp)
    exact (comap_measurable (augSeq S i Y (j + 1))).mono hle le_rfl

/-! ### Clearing demands split the packing -/

/-- A demand of at least `s` splits the packing: windows containing that period have
nonpositive surplus. -/
lemma pack_clear (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ)
    (j L : ℕ) (hj : s ≤ d j) :
    packing m (j + 1 + L) d (fun _ => s) =
      packing m j d (fun _ => s) + packing m L (fun k => d (k + (j + 1))) (fun _ => s) := by
  apply le_antisymm
  · obtain ⟨J, hJ, e⟩ := packing_attained m (j + 1 + L) hm d (fun _ => s)
    have hJ' : (∀ i ∈ J, i + m ≤ j + 1 + L) ∧ ∀ i ∈ J, ∀ k ∈ J, i < k → i + m ≤ k := hJ
    rw [e, ← Finset.sum_filter_add_sum_filter_not J (fun i => i + m ≤ j),
      ← Finset.sum_filter_add_sum_filter_not (J.filter fun i => ¬ (i + m ≤ j))
        (fun i => j + 1 ≤ i)]
    have h1 : ∑ i ∈ J.filter (fun i => i + m ≤ j), windowSurplus m d (fun _ => s) i ≤
        packing m j d (fun _ => s) := by
      refine le_packing hm d _ ?_
      show (∀ i ∈ J.filter (fun i => i + m ≤ j), i + m ≤ j) ∧
        ∀ i ∈ J.filter (fun i => i + m ≤ j), ∀ k ∈ J.filter (fun i => i + m ≤ j),
          i < k → i + m ≤ k
      exact ⟨fun i hi => (Finset.mem_filter.1 hi).2, fun i hi k hk hik =>
        hJ'.2 i (Finset.mem_filter.1 hi).1 k (Finset.mem_filter.1 hk).1 hik⟩
    have hJ2mem : ∀ i ∈ (J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i),
        i ∈ J ∧ j + 1 ≤ i := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_filter] at hi
      exact ⟨hi.1.1, hi.2⟩
    have h2 : ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i),
        windowSurplus m d (fun _ => s) i ≤
          packing m L (fun k => d (k + (j + 1))) (fun _ => s) := by
      have hinj : Set.InjOn (fun i => i - (j + 1))
          ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i) : Set ℕ) := by
        intro a ha b hb hab
        have ha2 := (hJ2mem a ha).2
        have hb2 := (hJ2mem b hb).2
        simp only at hab
        omega
      have hmem : ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i)).image
          (fun i => i - (j + 1)) ∈ windowCollections m L := by
        show (∀ i ∈ ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i)).image
            (fun i => i - (j + 1)), i + m ≤ L) ∧
          ∀ i ∈ ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i)).image
            (fun i => i - (j + 1)),
          ∀ k ∈ ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i)).image
            (fun i => i - (j + 1)), i < k → i + m ≤ k
        constructor
        · intro i hi
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          have ha1 := hJ'.1 a (hJ2mem a ha).1
          have ha2 := (hJ2mem a ha).2
          omega
        · intro i hi k hk hik
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
          have ha2 := (hJ2mem a ha).2
          have hb2 := (hJ2mem b hb).2
          have hab : a < b := by omega
          have := hJ'.2 a (hJ2mem a ha).1 b (hJ2mem b hb).1 hab
          omega
      have e2 : ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i),
          windowSurplus m d (fun _ => s) i =
          ∑ i ∈ ((J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => j + 1 ≤ i)).image
            (fun i => i - (j + 1)),
            windowSurplus m (fun k => d (k + (j + 1))) (fun _ => s) i := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi2 := (hJ2mem i hi).2
        simp only [windowSurplus]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        omega
      rw [e2]
      exact le_packing hm _ _ hmem
    have h3 : ∑ i ∈ (J.filter fun i => ¬ (i + m ≤ j)).filter (fun i => ¬ (j + 1 ≤ i)),
        windowSurplus m d (fun _ => s) i ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_filter] at hi
      have hi1 : j < i + m := by omega
      have hi2 : i ≤ j := by omega
      simp only [windowSurplus]
      have hmem : j - i ∈ Finset.range m := Finset.mem_range.2 (by omega)
      have hle : d (i + (j - i)) ≤ ∑ k ∈ Finset.range m, d (i + k) :=
        Finset.single_le_sum (f := fun k => d (i + k)) (fun k _ => hd _) hmem
      rw [show i + (j - i) = j by omega] at hle
      linarith
    linarith
  · obtain ⟨J1, hJ1, e1⟩ := packing_attained m j hm d (fun _ => s)
    obtain ⟨J2, hJ2, e2⟩ := packing_attained m L hm (fun k => d (k + (j + 1))) (fun _ => s)
    have hJ1' : (∀ i ∈ J1, i + m ≤ j) ∧ ∀ i ∈ J1, ∀ k ∈ J1, i < k → i + m ≤ k := hJ1
    have hJ2' : (∀ i ∈ J2, i + m ≤ L) ∧ ∀ i ∈ J2, ∀ k ∈ J2, i < k → i + m ≤ k := hJ2
    have hdisj : Disjoint J1 (J2.image (fun i => i + (j + 1))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hb
      have := hJ1'.1 _ ha
      omega
    have hinj : Set.InjOn (fun i => i + (j + 1)) (J2 : Set ℕ) := by
      intro a _ b _ hab
      simp only at hab
      omega
    have hmem : J1 ∪ J2.image (fun i => i + (j + 1)) ∈ windowCollections m (j + 1 + L) := by
      show (∀ i ∈ J1 ∪ J2.image (fun i => i + (j + 1)), i + m ≤ j + 1 + L) ∧
        ∀ i ∈ J1 ∪ J2.image (fun i => i + (j + 1)), ∀ k ∈ J1 ∪ J2.image (fun i => i + (j + 1)),
          i < k → i + m ≤ k
      constructor
      · intro i hi
        rcases Finset.mem_union.1 hi with hi | hi
        · have := hJ1'.1 i hi
          omega
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          have := hJ2'.1 a ha
          omega
      · intro i hi k hk hik
        rcases Finset.mem_union.1 hi with hi | hi <;> rcases Finset.mem_union.1 hk with hk | hk
        · exact hJ1'.2 i hi k hk hik
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hk
          have := hJ1'.1 i hi
          omega
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hi
          have := hJ1'.1 k hk
          omega
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
          have := hJ2'.2 a ha b hb (by omega)
          omega
    have hle := le_packing hm d (fun _ => s) hmem
    rw [Finset.sum_union hdisj, Finset.sum_image hinj] at hle
    rw [e1, e2]
    refine le_trans (le_of_eq ?_) hle
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [windowSurplus]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    omega

/-- Forward gain at period `k`: the expiry of period `k` under base stock `s`. -/
noncomputable def fg (m : ℕ) (d : ℕ → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  packing m (k + 1) d (fun _ => s) - packing m k d (fun _ => s)

/-- After a clearing demand the forward gains restart. -/
lemma fg_reset (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) {j k : ℕ}
    (hjk : j < k) (hj : s ≤ d j) :
    fg m d s k = fg m (fun i => d (i + (j + 1))) s (k - j - 1) := by
  unfold fg
  have e1 := pack_clear m hm d hd s j (k - j) hj
  have e2 := pack_clear m hm d hd s j (k - j - 1) hj
  rw [show j + 1 + (k - j) = k + 1 by omega] at e1
  rw [show j + 1 + (k - j - 1) = k by omega] at e2
  rw [e1, e2, show k - j - 1 + 1 = k - j by omega]
  ring

/-- A clearing demand in periods `1, …, k` couples the gains of a path and of its shift. -/
lemma fg_couple (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hj : s ≤ d j) :
    fg m d s (k + 1) = fg m (fun i => d (i + 1)) s k := by
  rw [fg_reset m hm d hd s (show j < k + 1 by omega) hj,
    fg_reset m hm (fun i => d (i + 1)) (fun i => hd _) s (show j - 1 < k by omega)
      (by rw [Nat.sub_add_cancel hj1]; exact hj)]
  have e : (fun i => (fun i => d (i + 1)) (i + (j - 1 + 1))) = fun i => d (i + (j + 1)) := by
    funext i
    simp only
    congr 1
    omega
  rw [e, show k + 1 - j - 1 = k - (j - 1) - 1 by omega]

lemma fg_meas (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (k : ℕ) :
    Measurable (fun c : ℕ → ℝ => fg m c s k) :=
  (pack_meas hm (fun k (c : ℕ → ℝ) => c k) (fun k => measurable_pi_apply _) s (k + 1)).sub
    (pack_meas hm (fun k (c : ℕ → ℝ) => c k) (fun k => measurable_pi_apply _) s k)

/-! ### Expiry statistics converge -/

/-- Mean of `f` of the forward gain at period `k` under i.i.d. demand with law `μ`. -/
noncomputable def ak (μ : Measure ℝ) (m : ℕ) (s : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ c, f (fg m c s k) ∂(Measure.infinitePi fun _ : ℕ => μ)

lemma integral_path {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k : ℕ)
    (F : (ℕ → ℝ) → ℝ) (hF : Measurable F) :
    ∫ ω, F (fun i => S.D (i + k) ω) ∂S.P = ∫ c, F c ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  rw [← demand_law_shift S k, integral_map
    (measurable_pi_lambda _ fun i => demand_meas S (i + k)).aemeasurable
    hF.aestronglyMeasurable]

lemma integral_path0 {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)
    (F : (ℕ → ℝ) → ℝ) (hF : Measurable F) :
    ∫ ω, F (fun i => S.D i ω) ∂S.P = ∫ c, F c ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  simpa using integral_path S 0 F hF

lemma noclear_prob {μ : Measure ℝ} (S : DemandEnv μ) (s : ℝ) (k : ℕ) :
    S.P {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} = μ (Set.Iio s) ^ k := by
  have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (demand_iIndep S)) (Finset.Icc 1 k)
    (sets := fun _ => Set.Iio s) (fun _ _ => measurableSet_Iio)
  have e : {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} =
      ⋂ i ∈ Finset.Icc 1 k, S.D i ⁻¹' Set.Iio s := by
    ext ω
    simp
  have hi : ∀ i, S.P (S.D i ⁻¹' Set.Iio s) = μ (Set.Iio s) := fun i => by
    rw [← Measure.map_apply (demand_meas S i) measurableSet_Iio, S.law i]
  rw [e, h]
  simp [hi]

lemma noclear_meas {μ : Measure ℝ} (S : DemandEnv μ) (s : ℝ) (k : ℕ) :
    MeasurableSet {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} := by
  have e : {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} =
      ⋂ i ∈ Finset.Icc 1 k, S.D i ⁻¹' Set.Iio s := by
    ext ω
    simp
  rw [e]
  exact Finset.measurableSet_biInter _ fun i _ => demand_meas S i measurableSet_Iio

lemma int_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ} (hG : Measurable G) (B : ℝ) (h0 : ∀ ω, 0 ≤ G ω) (hB : ∀ ω, G ω ≤ B) :
    Integrable G P :=
  Integrable.of_bound hG.aestronglyMeasurable B (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
    exact hB ω)

lemma ak_couple {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) (k : ℕ) :
    |ak μ m s f (k + 1) - ak μ m s f k| ≤ B * (μ (Set.Iio s)).toReal ^ k := by
  have hF : ∀ j, Measurable (fun c : ℕ → ℝ => f (fg m c s j)) := fun j =>
    hf.comp (fg_meas m hm s j)
  have hD : Measurable (fun ω (i : ℕ) => S.D i ω) :=
    measurable_pi_lambda _ fun i => demand_meas S i
  have hD1 : Measurable (fun ω (i : ℕ) => S.D (i + 1) ω) :=
    measurable_pi_lambda _ fun i => demand_meas S (i + 1)
  have e1 : ak μ m s f (k + 1) = ∫ ω, f (fg m (fun i => S.D i ω) s (k + 1)) ∂S.P :=
    (integral_path0 S _ (hF (k + 1))).symm
  have e2 : ak μ m s f k = ∫ ω, f (fg m (fun i => S.D (i + 1) ω) s k) ∂S.P :=
    (integral_path S 1 _ (hF k)).symm
  have i1 : Integrable (fun ω => f (fg m (fun i => S.D i ω) s (k + 1))) S.P :=
    int_bdd ((hF (k + 1)).comp hD) B (fun _ => hf0 _) (fun _ => hfB _)
  have i2 : Integrable (fun ω => f (fg m (fun i => S.D (i + 1) ω) s k)) S.P :=
    int_bdd ((hF k).comp hD1) B (fun _ => hf0 _) (fun _ => hfB _)
  have hA := noclear_meas S s k
  have hpt : ∀ᵐ ω ∂S.P, |f (fg m (fun i => S.D i ω) s (k + 1)) -
      f (fg m (fun i => S.D (i + 1) ω) s k)| ≤
        B * Set.indicator {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} 1 ω := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    by_cases hc : ∀ j ∈ Finset.Icc 1 k, S.D j ω < s
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} from hc),
        Pi.one_apply, mul_one, abs_le]
      have a1 := hf0 (fg m (fun i => S.D i ω) s (k + 1))
      have a2 := hfB (fg m (fun i => S.D i ω) s (k + 1))
      have a3 := hf0 (fg m (fun i => S.D (i + 1) ω) s k)
      have a4 := hfB (fg m (fun i => S.D (i + 1) ω) s k)
      constructor <;> linarith
    · push_neg at hc
      obtain ⟨j, hj, hjs⟩ := hc
      rw [Finset.mem_Icc] at hj
      have hcpl := fg_couple m hm (fun i => S.D i ω) hω s hj.1 hj.2 hjs
      have heq : f (fg m (fun i => S.D i ω) s (k + 1)) = f (fg m (fun i => S.D (i + 1) ω) s k) := by
        rw [hcpl]
      rw [heq, sub_self, abs_zero]
      exact mul_nonneg ((hf0 0).trans (hfB 0)) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [e1, e2, ← integral_sub i1 i2]
  calc |∫ ω, (f (fg m (fun i => S.D i ω) s (k + 1)) - f (fg m (fun i => S.D (i + 1) ω) s k))
        ∂S.P|
      ≤ ∫ ω, |f (fg m (fun i => S.D i ω) s (k + 1)) - f (fg m (fun i => S.D (i + 1) ω) s k)|
        ∂S.P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, B * Set.indicator {ω | ∀ j ∈ Finset.Icc 1 k, S.D j ω < s} 1 ω ∂S.P :=
        integral_mono_ae (i1.sub i2).abs
          ((integrable_const (1 : ℝ)).indicator hA |>.const_mul B) hpt
    _ = B * (μ (Set.Iio s)).toReal ^ k := by
        rw [integral_const_mul, integral_indicator_one hA, Measure.real, noclear_prob,
          ENNReal.toReal_pow]

lemma ak_lim {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) (hr : (μ (Set.Iio s)).toReal < 1) :
    ∃ L, Tendsto (ak μ m s f) atTop (nhds L) ∧
      ∀ k, |ak μ m s f k - L| ≤
        B * (μ (Set.Iio s)).toReal ^ k / (1 - (μ (Set.Iio s)).toReal) := by
  have hu : ∀ n, dist (ak μ m s f n) (ak μ m s f (n + 1)) ≤
      B * (μ (Set.Iio s)).toReal ^ n := by
    intro n
    rw [Real.dist_eq, abs_sub_comm]
    exact ak_couple hμ S m hm s f hf B hf0 hfB n
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr hu)
  refine ⟨L, hL, fun k => ?_⟩
  have := dist_le_of_le_geometric_of_tendsto _ _ hr hu hL k
  rwa [Real.dist_eq] at this

lemma ak_nonneg (μ : Measure ℝ) (m : ℕ) (s : ℝ) (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x) (k : ℕ) :
    0 ≤ ak μ m s f k :=
  integral_nonneg fun _ => hf0 _

/-! ### Reversal and the expiry frequency -/

/-- The permutation of periods that reverses the first `n` of them. -/
def rv (n k : ℕ) : ℕ := if k < n then n - 1 - k else k

lemma rv_inj (n : ℕ) : Function.Injective (rv n) := by
  intro a b h
  unfold rv at h
  split_ifs at h <;> omega

lemma law_rv {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (n : ℕ) :
    S.P.map (fun ω (k : ℕ) => S.D (rv n k) ω) = Measure.infinitePi (fun _ : ℕ => μ) := by
  have hind : iIndepFun (fun k => S.D (rv n k)) S.P :=
    (demand_iIndep S).precomp (rv_inj n)
  refine (hind.map_fun_eq_infinitePi_map (fun k => demand_meas S (rv n k))).trans ?_
  congr 1
  funext k
  exact S.law (rv n k)

lemma gain_eq_fg (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) (ht : t < n) :
    gain m n d s t = fg m (fun k => d (rv n k)) s (n - 1 - t) := by
  unfold gain fg
  rw [show n - 1 - t + 1 = n - t by omega, show n - (t + 1) = n - 1 - t by omega]
  congr 1
  · exact packing_congr m _ _ fun k hk => by
      simp only [rev, rv, if_pos (show k < n by omega)]
  · exact packing_congr m _ _ fun k hk => by
      simp only [rev, rv, if_pos (show k < n by omega)]

/-- The backward gain at `t` has the law of the forward gain at `n - 1 - t`. -/
lemma integral_gain {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)
    (hm : 1 ≤ m) (s : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (n t : ℕ) (ht : t < n) :
    ∫ ω, f (gain m n (fun k => S.D k ω) s t) ∂S.P = ak μ m s f (n - 1 - t) := by
  simp_rw [gain_eq_fg m n _ s t ht]
  unfold ak
  rw [← law_rv S n, integral_map (f := fun c : ℕ → ℝ => f (fg m c s (n - 1 - t)))
    (measurable_pi_lambda _ fun i => demand_meas S (rv n i)).aemeasurable
    (hf.comp (fg_meas m hm s _)).aestronglyMeasurable]

lemma expiry_eq_fg (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) (hs : 0 ≤ s)
    (t : ℕ) : expiry m d (fun _ => s) t = fg m d s t := by
  have h1 := fifo_expiry_eq_packing m hm d (fun _ => s) hd (fun _ => hs) (t + 1)
  have h2 := fifo_expiry_eq_packing m hm d (fun _ => s) hd (fun _ => hs) t
  rw [Finset.sum_range_succ] at h1
  unfold fg
  linarith

lemma fg_nonneg (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) (hs : 0 ≤ s)
    (t : ℕ) : 0 ≤ fg m d s t := by
  rw [← expiry_eq_fg m hm d hd s hs t]
  exact expiry_nonneg m d _ t

noncomputable def ipos (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma ipos_meas : Measurable ipos :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma ipos_nonneg (x : ℝ) : 0 ≤ ipos x := by
  unfold ipos
  split_ifs <;> norm_num

lemma ipos_le (x : ℝ) : ipos x ≤ 1 := by
  unfold ipos
  split_ifs <;> norm_num

lemma prob_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : Ω → ℝ) (hG : Measurable G) :
    P {ω | 0 < G ω} = ENNReal.ofReal (∫ ω, ipos (G ω) ∂P) := by
  have e : (fun ω => ipos (G ω)) = Set.indicator {ω | 0 < G ω} 1 := by
    funext ω
    by_cases h : 0 < G ω
    · simp [ipos, h]
    · simp [ipos, h]
  have hA : MeasurableSet {ω | 0 < G ω} := hG measurableSet_Ioi
  rw [e, integral_indicator_one hA, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma prob_expiry {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : 0 ≤ s) (t : ℕ) :
    S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t} =
      ENNReal.ofReal (ak μ m s ipos t) := by
  have hae : ∀ᵐ ω ∂S.P, expiry m (fun k => S.D k ω) (fun _ => s) t =
      fg m (fun k => S.D k ω) s t := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω using expiry_eq_fg m hm _ hω s hs t
  have hset : S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t} =
      S.P {ω | 0 < fg m (fun k => S.D k ω) s t} := by
    refine measure_congr (hae.mono fun ω hω => ?_)
    show (0 < expiry m (fun k => S.D k ω) (fun _ => s) t) = (0 < fg m (fun k => S.D k ω) s t)
    rw [hω]
  have hD : Measurable (fun ω (i : ℕ) => S.D i ω) :=
    measurable_pi_lambda _ fun i => demand_meas S i
  rw [hset, prob_pos (fun ω => fg m (fun k => S.D k ω) s t) ((fg_meas m hm s t).comp hD)]
  unfold ak
  rw [← integral_path0 S (fun c => ipos (fg m c s t)) (ipos_meas.comp (fg_meas m hm s t))]

lemma cesaro_geom (a : ℕ → ℝ) (L C r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (hC : 0 ≤ C)
    (h : ∀ k, |a k - L| ≤ C * r ^ k / (1 - r)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k) atTop (nhds L) := by
  have h1r : 0 < 1 - r := by linarith
  have hgeo : ∀ n, ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := fun n => by
    rw [← tsum_geometric_of_lt_one hr0 hr]
    exact (summable_geometric_of_lt_one hr0 hr).sum_le_tsum _ fun i _ => pow_nonneg hr0 i
  have hb : ∀ n : ℕ, 1 ≤ n →
      |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k - L| ≤ C / (1 - r) ^ 2 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k - L =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (a k - L) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    rw [e, abs_mul, abs_inv, abs_of_pos hn']
    have h2 : |∑ k ∈ Finset.range n, (a k - L)| ≤ C / (1 - r) ^ 2 := by
      calc |∑ k ∈ Finset.range n, (a k - L)| ≤ ∑ k ∈ Finset.range n, |a k - L| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, C / (1 - r) * r ^ k :=
            Finset.sum_le_sum fun k _ => by
              calc |a k - L| ≤ C * r ^ k / (1 - r) := h k
                _ = C / (1 - r) * r ^ k := by ring
        _ = C / (1 - r) * ∑ k ∈ Finset.range n, r ^ k := by rw [Finset.mul_sum]
        _ ≤ C / (1 - r) * (1 - r)⁻¹ := by gcongr; exact hgeo n
        _ = C / (1 - r) ^ 2 := by field_simp
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (a k - L)| ≤ (n : ℝ)⁻¹ * (C / (1 - r) ^ 2) := by
          gcongr
      _ = C / (1 - r) ^ 2 / n := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    (eventually_atTop.2 ⟨1, fun n hn => by rw [Real.norm_eq_abs]; exact hb n hn⟩)
    (tendsto_const_div_atTop_nhds_zero_nat _)

lemma expFreq_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : 0 ≤ s) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ak μ m s ipos t) atTop
      (nhds L)) :
    expiryFrequency S m s = ENNReal.ofReal L := by
  unfold expiryFrequency
  have e : ∀ n : ℕ, (n : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range n,
      S.P {ω | 0 < expiry m (fun k => S.D k ω) (fun _ => s) t} =
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ak μ m s ipos t) := by
    intro n
    simp_rw [prob_expiry hμ S m hm s hs]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => ak_nonneg μ m s ipos ipos_nonneg t)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)),
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  simp_rw [e]
  exact (ENNReal.tendsto_ofReal hL).limsup_eq

/-! ### Sufficiency -/

/-- Greedy covering with partial credit: positive backward gains are paid for by expiry, up to
the shortfall of the stock below `s` at the start of each covered window. -/
lemma greedy2 (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (Y E : ℕ → ℝ)
    (hE : ∀ t, 0 ≤ E t)
    (hwin : ∀ t, t + m ≤ L →
      Y t - ∑ j ∈ Finset.range m, d (t + j) ≤ ∑ j ∈ Finset.range m, E (t + j)) :
    ∀ a, ∑ t ∈ Finset.Ico a L, gain m L d s t ≤
      ∑ t ∈ Finset.Ico a L, (E t + ipos (gain m L d s t) * max 0 (s - Y t)) := by
  suffices H : ∀ k a, L - a ≤ k → ∑ t ∈ Finset.Ico a L, gain m L d s t ≤
      ∑ t ∈ Finset.Ico a L, (E t + ipos (gain m L d s t) * max 0 (s - Y t)) from
    fun a => H _ a le_rfl
  have hterm : ∀ t, 0 ≤ ipos (gain m L d s t) * max 0 (s - Y t) := fun t =>
    mul_nonneg (ipos_nonneg _) (le_max_left _ _)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha
    rcases le_or_gt L a with haL | haL
    · rw [Finset.Ico_eq_empty_of_le haL]
      simp
    · by_cases hc : 0 < gain m L d s a
      · obtain ⟨htm, hsum⟩ := gain_window m L hm d s a hc
        have h1 : a ≤ a + m := by omega
        rw [← Finset.sum_Ico_consecutive _ h1 htm, ← Finset.sum_Ico_consecutive _ h1 htm]
        have hB : ∑ t ∈ Finset.Ico a (a + m), gain m L d s t =
            s - ∑ j ∈ Finset.range m, d (a + j) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          exact hsum
        have hC : ∑ t ∈ Finset.Ico a (a + m), E t = ∑ j ∈ Finset.range m, E (a + j) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        have hD : ipos (gain m L d s a) * max 0 (s - Y a) ≤
            ∑ t ∈ Finset.Ico a (a + m), ipos (gain m L d s t) * max 0 (s - Y t) :=
          Finset.single_le_sum (f := fun t => ipos (gain m L d s t) * max 0 (s - Y t))
            (fun t _ => hterm t) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        have hpos : ipos (gain m L d s a) = 1 := by simp [ipos, hc]
        rw [hpos, one_mul] at hD
        have hW := hwin a htm
        have hrest := ih (L - (a + m)) (by omega) (a + m) le_rfl
        rw [Finset.sum_add_distrib, hC]
        have := le_max_right (0 : ℝ) (s - Y a)
        linarith
      · have h0 : gain m L d s a = 0 := by
          rcases (gain_nonneg m L hm d s a).lt_or_eq with h | h
          · exact absurd h hc
          · exact h.symm
        rw [Finset.sum_eq_sum_Ico_succ_bot haL, Finset.sum_eq_sum_Ico_succ_bot haL]
        have hrest := ih (L - (a + 1)) (by omega) (a + 1) le_rfl
        have := hterm a
        have := hE a
        linarith

/-- The newsvendor cost plus the net marginal saving bounds the mismatch at any stock. -/
lemma mism_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (y : ℝ) :
    mismatch μ h p (nvTarget μ h p) + (p - (p + h) * (μ (Set.Iio (nvTarget μ h p))).toReal) *
      max 0 (nvTarget μ h p - y) ≤ mismatch μ h p y := by
  rcases le_or_gt y (nvTarget μ h p) with hy | hy
  · have := mismatch_sub_ge μ hint hh.le hp.le y (nvTarget μ h p) _ measurableSet_Iio
      (fun x => sub_ge_Iio hh.le hp.le y (nvTarget μ h p) x)
    rw [max_eq_right (by linarith), Measure.real] at *
    nlinarith
  · rw [max_eq_left (by linarith), mul_zero, add_zero]
    exact nvCost_le_mismatch μ hμ hint hh hp y

lemma stock_nonneg' (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  stock_nonneg m d y t

/-- The future-dependence of a backward gain. -/
lemma gain_meas_env {μ : Measure ℝ} (S : DemandEnv μ) (m n : ℕ) (hm : 1 ≤ m) (s : ℝ) (t : ℕ)
    (M : MeasurableSpace S.Ω) (hM : ∀ j : ℕ, Measurable[M] (S.D (t + j))) :
    Measurable[M] (fun ω => gain m n (fun k => S.D k ω) s t) := by
  simp_rw [gain_future m n _ s t]
  exact (pack_meas hm (fun k ω => S.D (t + (n - 1 - t - k)) ω) (fun k => hM _) s _).sub
    (pack_meas hm (fun k ω => S.D (t + (n - 1 - t - k)) ω) (fun k => hM _) s _)

lemma cost_meas_env {μ : Measure ℝ} (S : DemandEnv μ) (π : Policy S) (m : ℕ) (h p w : ℝ)
    (t : ℕ) : Measurable (fun ω => ENNReal.ofReal
      (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t)) := by
  have hY : Measurable (fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) :=
    (meas_stock S π m t).mono (S.𝓕.le t) le_rfl
  have hE : Measurable (fun ω => expiry m (fun k => S.D k ω) (fun k => π.y k ω) t) := by
    have h1 : Measurable[S.𝓕 (t + 1)] (fun ω => expiry m (fun k => S.D k ω)
        (fun k => π.y k ω) t) := by
      simp only [expiry, postInv]
      exact meas_leftover (fun j => meas_postOrder m
        (fun i => (meas_preInv S π m t i).mono (S.𝓕.mono (Nat.le_succ t)) le_rfl)
        ((π.adapted t).mono (S.𝓕.mono (Nat.le_succ t)) le_rfl) j) (S.meas t) 0
    exact h1.mono (S.𝓕.le _) le_rfl
  exact (((lossAt_meas2 h p).comp (hY.prodMk (demand_meas S t))).add
    (measurable_const.mul hE)).ennreal_ofReal

/-- Main inequality behind sufficiency, over a horizon of `n` periods. -/
lemma suff_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (L r : ℝ) (hr : r = (μ (Set.Iio (nvTarget μ h p))).toReal) (hr1 : r < 1)
    (hL0 : 0 ≤ L)
    (hbd : ∀ k, |ak μ m (nvTarget μ h p) ipos k - L| ≤ 1 * r ^ k / (1 - r))
    (hrate : w * L ≤ p - (p + h) * r) (S : DemandEnv μ) (π : Policy S) (n : ℕ) :
    ENNReal.ofReal (n * mismatch μ h p (nvTarget μ h p) +
        w * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => nvTarget μ h p) ∂S.P) ≤
      (∫⁻ ω, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P) +
        ENNReal.ofReal (w * nvTarget μ h p / (1 - r) ^ 2) := by
  obtain ⟨hz0, -, hzlt⟩ := nvTarget_spec μ hμ hh hp
  have hr0 : 0 ≤ r := by rw [hr]; exact ENNReal.toReal_nonneg
  have h1r : 0 < 1 - r := by linarith
  have hrate0 : 0 ≤ p - (p + h) * r := le_trans (mul_nonneg hw hL0) hrate
  have hB0 : 0 ≤ mismatch μ h p (nvTarget μ h p) := nvCost_nonneg μ hh.le hp.le
  obtain ⟨z, hz⟩ : ∃ z, z = nvTarget μ h p := ⟨_, rfl⟩
  rw [← hz] at hbd hB0 hz0 hr ⊢
  -- measurability
  have hYm : ∀ t, Measurable
      (fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) :=
    fun t => (meas_stock S π m t).mono (S.𝓕.le t) le_rfl
  have hGm : ∀ t, Measurable (fun ω => gain m n (fun k => S.D k ω) z t) := fun t =>
    gain_meas_env S m n hm z t _ fun j => demand_meas S (t + j)
  have hPm : Measurable (fun ω => packing m n (fun k => S.D k ω) (fun _ => z)) :=
    pack_meas hm (fun k ω => S.D k ω) (fun k => demand_meas S k) z n
  have hPint : Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => z)) S.P :=
    pack_integrable hm (fun k ω => S.D k ω) (fun k => demand_meas S k)
      (fun k => demand_integrable hint S k) z n
  have hlossm : ∀ t, Measurable (fun ω => lossAt h p
      (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) := fun t =>
    (lossAt_meas2 h p).comp ((hYm t).prodMk (demand_meas S t))
  have hmaxm : ∀ t, Measurable (fun ω =>
      max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)) := fun t =>
    measurable_const.max (measurable_const.sub (hYm t))
  have hIm : ∀ t, Measurable (fun ω =>
      ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)) *
        ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t))) :=
    fun t => ((ipos_meas.comp (hGm t)).ennreal_ofReal).mul (hmaxm t).ennreal_ofReal
  -- the pathwise inequality
  have hpath : ∀ᵐ ω ∂S.P, (∑ t ∈ Finset.range n, lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) +
        w * packing m n (fun k => S.D k ω) (fun _ => z) ≤
      (∑ t ∈ Finset.range n,
        periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) +
        w * ∑ t ∈ Finset.range n, ipos (gain m n (fun k => S.D k ω) z t) *
          max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    have hg := greedy2 m n hm (fun k => S.D k ω) z
      (fun t => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)
      (fun t => expiry m (fun k => S.D k ω) (fun k => π.y k ω) t)
      (fun t => expiry_nonneg m _ _ t)
      (fun t _ => window_env m _ _ hω t) 0
    rw [Nat.Ico_zero_eq_range, gain_sum m n hm _ z, Finset.sum_add_distrib] at hg
    have e1 : ∑ t ∈ Finset.range n, periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t =
        ∑ t ∈ Finset.range n, lossAt h p
          (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω) +
        w * ∑ t ∈ Finset.range n, expiry m (fun k => S.D k ω) (fun k => π.y k ω) t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rfl
    rw [e1]
    have := mul_le_mul_of_nonneg_left hg hw
    rw [mul_add] at this
    linarith
  -- integrate the pathwise inequality
  have hint1 := lintegral_mono_ae (hpath.mono fun ω hω => ENNReal.ofReal_le_ofReal hω)
  have hlossnn : ∀ t ω, 0 ≤ lossAt h p
      (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω) :=
    fun t ω => lossAt_nonneg hh.le hp.le _ _
  have hPnn : ∀ ω, 0 ≤ packing m n (fun k => S.D k ω) (fun _ => z) := fun ω =>
    pack_nonneg hm _ z n
  have hcnn : ∀ t ω, 0 ≤ periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t :=
    fun t ω => add_nonneg (hlossnn t ω) (mul_nonneg hw (expiry_nonneg m _ _ t))
  have himnn : ∀ t ω, 0 ≤ ipos (gain m n (fun k => S.D k ω) z t) *
      max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) := fun t ω =>
    mul_nonneg (ipos_nonneg _) (le_max_left _ _)
  -- left side
  have hLHS : ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) +
        w * packing m n (fun k => S.D k ω) (fun _ => z)) ∂S.P =
      ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) ∂S.P +
      ENNReal.ofReal w * ∫⁻ ω, ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z))
        ∂S.P := by
    have e : ∀ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) +
        w * packing m n (fun k => S.D k ω) (fun _ => z)) =
        (∑ t ∈ Finset.range n, ENNReal.ofReal (lossAt h p
          (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω))) +
        ENNReal.ofReal w * ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z)) := by
      intro ω
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => hlossnn t ω)
        (mul_nonneg hw (hPnn ω)), ENNReal.ofReal_sum_of_nonneg fun t _ => hlossnn t ω,
        ENNReal.ofReal_mul hw]
    simp_rw [e]
    rw [lintegral_add_left (Finset.measurable_sum _ fun t _ => (hlossm t).ennreal_ofReal),
      lintegral_finsetSum _ fun t _ => (hlossm t).ennreal_ofReal,
      lintegral_const_mul _ hPm.ennreal_ofReal]
  -- right side
  have hRHS : ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n,
        periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) +
        w * ∑ t ∈ Finset.range n, ipos (gain m n (fun k => S.D k ω) z t) *
          max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)) ∂S.P =
      (∫⁻ ω, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P) +
      ENNReal.ofReal w * ∑ t ∈ Finset.range n, ∫⁻ ω,
        ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)) *
          ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
            (fun k => π.y k ω) t)) ∂S.P := by
    have e : ∀ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n,
        periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) +
        w * ∑ t ∈ Finset.range n, ipos (gain m n (fun k => S.D k ω) z t) *
          max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)) =
        (∑ t ∈ Finset.range n,
          ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t)) +
        ENNReal.ofReal w * ∑ t ∈ Finset.range n,
          ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)) *
            ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
              (fun k => π.y k ω) t)) := by
      intro ω
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => hcnn t ω)
        (mul_nonneg hw (Finset.sum_nonneg fun t _ => himnn t ω)),
        ENNReal.ofReal_sum_of_nonneg fun t _ => hcnn t ω, ENNReal.ofReal_mul hw,
        ENNReal.ofReal_sum_of_nonneg fun t _ => himnn t ω]
      congr 2
      refine Finset.sum_congr rfl fun t _ => ?_
      exact ENNReal.ofReal_mul (ipos_nonneg _)
    simp_rw [e]
    rw [lintegral_add_left (Finset.measurable_sum _ fun t _ =>
        (cost_meas_env S π m h p w t)),
      lintegral_const_mul _ (Finset.measurable_sum _ fun t _ => hIm t),
      lintegral_finsetSum _ fun t _ => hIm t]
  rw [hLHS, hRHS] at hint1
  -- the mismatch part
  have hmis : ∀ t, ENNReal.ofReal (mismatch μ h p z) + ENNReal.ofReal (p - (p + h) * r) *
      ∫⁻ ω, ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
        (fun k => π.y k ω) t)) ∂S.P ≤
      ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) ∂S.P := by
    intro t
    have hind : IndepFun (fun ω => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)
        (S.D t) S.P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (S.indep t).symm (meas_stock S π m t).comap_le
    have h1 := lintegral_indep (hYm t) (demand_meas S t) hind _
      (lossAt_meas2 h p).ennreal_ofReal
    rw [S.law t] at h1
    rw [h1, ← lintegral_const_mul _ (hmaxm t).ennreal_ofReal]
    have hc : ENNReal.ofReal (mismatch μ h p z) = ∫⁻ _ω, ENNReal.ofReal (mismatch μ h p z) ∂S.P := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hc, ← lintegral_add_left measurable_const]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [mismatch_lintegral μ hint hh.le hp.le, ← ENNReal.ofReal_mul hrate0,
      ← ENNReal.ofReal_add hB0 (mul_nonneg hrate0 (le_max_left _ _))]
    apply ENNReal.ofReal_le_ofReal
    have := mism_lower μ hμ hint hh hp
      (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)
    rw [← hz, ← hr] at this
    linarith
  -- the gain part
  have hprod : ∀ t ∈ Finset.range n, ∫⁻ ω,
      ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)) *
        ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
          (fun k => π.y k ω) t)) ∂S.P ≤
      ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * ∫⁻ ω, ENNReal.ofReal
        (max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)) ∂S.P := by
    intro t ht
    have ht' : t < n := Finset.mem_range.1 ht
    have hind : IndepFun (fun ω => max 0 (z - stockAfterOrder m (fun k => S.D k ω)
        (fun k => π.y k ω) t)) (fun ω => gain m n (fun k => S.D k ω) z t) S.P :=
      indep_future_env S t _ (meas_stock S π m t) (f := fun y => max 0 (z - y))
        (measurable_const.max (measurable_const.sub measurable_id))
        (fun M hM => gain_meas_env S m n hm z t M hM)
    have hind2 : IndepFun (fun ω => ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)))
        (fun ω => ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
          (fun k => π.y k ω) t))) S.P :=
      hind.symm.comp (ENNReal.measurable_ofReal.comp ipos_meas) ENNReal.measurable_ofReal
    have hIp : Measurable (fun ω => ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t))) :=
      (ipos_meas.comp (hGm t)).ennreal_ofReal
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      hIp (hmaxm t).ennreal_ofReal hind2
    simp only [Pi.mul_apply] at hmul
    rw [hmul]
    gcongr
    have hGi : Integrable (fun ω => ipos (gain m n (fun k => S.D k ω) z t)) S.P :=
      int_bdd (ipos_meas.comp (hGm t)) 1 (fun _ => ipos_nonneg _) (fun _ => ipos_le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun _ => ipos_nonneg _),
      integral_gain S m hm z ipos ipos_meas n t ht']
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨-, h2⟩ := abs_le.1 (hbd (n - 1 - t))
    rw [one_mul] at h2
    linarith
  -- each shortfall is at most z
  have hXle : ∀ t, ∫⁻ ω, ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
      (fun k => π.y k ω) t)) ∂S.P ≤ ENNReal.ofReal z := by
    intro t
    calc ∫⁻ ω, ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
          (fun k => π.y k ω) t)) ∂S.P ≤ ∫⁻ _ω, ENNReal.ofReal z ∂S.P := by
          apply lintegral_mono
          intro ω
          apply ENNReal.ofReal_le_ofReal
          have := stock_nonneg m (fun k => S.D k ω) (fun k => π.y k ω) t
          exact max_le hz0 (by linarith)
      _ = ENNReal.ofReal z := by rw [lintegral_const, measure_univ, mul_one]
  -- combine
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ≥0∞, X = fun t => ∫⁻ ω, ENNReal.ofReal
      (max 0 (z - stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t)) ∂S.P := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0∞, A = ∫⁻ ω, ∑ t ∈ Finset.range n,
      ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P :=
    ⟨_, rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : ℝ≥0∞, Pl = ∫⁻ ω, ENNReal.ofReal
      (packing m n (fun k => S.D k ω) (fun _ => z)) ∂S.P := ⟨_, rfl⟩
  have hmis' : ∀ t, ENNReal.ofReal (mismatch μ h p z) + ENNReal.ofReal (p - (p + h) * r) * X t ≤
      ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) ∂S.P := by
    intro t
    rw [hX]
    exact hmis t
  have hprod' : ∀ t ∈ Finset.range n, ∫⁻ ω,
      ENNReal.ofReal (ipos (gain m n (fun k => S.D k ω) z t)) *
        ENNReal.ofReal (max 0 (z - stockAfterOrder m (fun k => S.D k ω)
          (fun k => π.y k ω) t)) ∂S.P ≤
      ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t := by
    intro t ht
    rw [hX]
    exact hprod t ht
  have hXle' : ∀ t, X t ≤ ENNReal.ofReal z := fun t => by rw [hX]; exact hXle t
  rw [← hA, ← hPl] at hint1
  have key1 : (n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p z) +
      ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t + ENNReal.ofReal w * Pl ≤
      A + ENNReal.ofReal w * ∑ t ∈ Finset.range n,
        ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t := by
    calc (n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p z) +
          ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t + ENNReal.ofReal w * Pl
        = ∑ t ∈ Finset.range n, (ENNReal.ofReal (mismatch μ h p z) +
            ENNReal.ofReal (p - (p + h) * r) * X t) + ENNReal.ofReal w * Pl := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
            (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t) (S.D t ω)) ∂S.P +
          ENNReal.ofReal w * Pl := by
          gcongr with t ht
          exact hmis' t
      _ ≤ _ := hint1
      _ ≤ A + ENNReal.ofReal w * ∑ t ∈ Finset.range n,
            ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t := by
          gcongr with t ht
          exact hprod' t ht
  have hgeo : ∑ t ∈ Finset.range n, r ^ (n - 1 - t) / (1 - r) ≤ 1 / (1 - r) ^ 2 := by
    have e : ∑ t ∈ Finset.range n, r ^ (n - 1 - t) / (1 - r) =
        ∑ k ∈ Finset.range n, r ^ k / (1 - r) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      congr 2
      omega
    rw [e, ← Finset.sum_div]
    have hg : ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0 hr1]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun i _ => pow_nonneg hr0 i
    rw [div_le_iff₀ h1r]
    calc ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := hg
      _ = 1 / (1 - r) ^ 2 * (1 - r) := by field_simp
  have key2 : ENNReal.ofReal w * ∑ t ∈ Finset.range n,
      ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t ≤
      ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
        ENNReal.ofReal (w * z / (1 - r) ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range n, ENNReal.ofReal w *
          (ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t)
        ≤ ∑ t ∈ Finset.range n, (ENNReal.ofReal (p - (p + h) * r) * X t +
            ENNReal.ofReal (w * z * (r ^ (n - 1 - t) / (1 - r)))) := by
          gcongr with t ht
          have he : 0 ≤ r ^ (n - 1 - t) / (1 - r) := div_nonneg (pow_nonneg hr0 _) h1r.le
          rw [← mul_assoc, ← ENNReal.ofReal_mul hw, mul_add,
            ENNReal.ofReal_add (mul_nonneg hw hL0) (mul_nonneg hw he), add_mul]
          refine add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hrate) zero_le) ?_
          · calc ENNReal.ofReal (w * (r ^ (n - 1 - t) / (1 - r))) * X t
                ≤ ENNReal.ofReal (w * (r ^ (n - 1 - t) / (1 - r))) * ENNReal.ofReal z := by
                  gcongr
                  exact hXle' t
              _ = ENNReal.ofReal (w * z * (r ^ (n - 1 - t) / (1 - r))) := by
                  rw [← ENNReal.ofReal_mul (mul_nonneg hw he)]
                  ring_nf
      _ = ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
            ENNReal.ofReal (∑ t ∈ Finset.range n, w * z * (r ^ (n - 1 - t) / (1 - r))) := by
          rw [Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun t _ =>
            mul_nonneg (mul_nonneg hw hz0) (div_nonneg (pow_nonneg hr0 _) h1r.le)]
      _ ≤ _ := by
          gcongr
          rw [← Finset.mul_sum]
          calc w * z * ∑ t ∈ Finset.range n, r ^ (n - 1 - t) / (1 - r)
              ≤ w * z * (1 / (1 - r) ^ 2) := by gcongr
            _ = w * z / (1 - r) ^ 2 := by ring
  have hCfin : ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun t _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hXle' t)
  have key3 : (n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p z) + ENNReal.ofReal w * Pl ≤
      A + ENNReal.ofReal (w * z / (1 - r) ^ 2) := by
    refine ENNReal.le_of_add_le_add_left hCfin ?_
    calc ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
          ((n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p z) + ENNReal.ofReal w * Pl)
        = (n : ℝ≥0∞) * ENNReal.ofReal (mismatch μ h p z) +
          ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
            ENNReal.ofReal w * Pl := by ring
      _ ≤ A + ENNReal.ofReal w * ∑ t ∈ Finset.range n,
            ENNReal.ofReal (L + r ^ (n - 1 - t) / (1 - r)) * X t := key1
      _ ≤ A + (∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
            ENNReal.ofReal (w * z / (1 - r) ^ 2)) := by gcongr
      _ = ∑ t ∈ Finset.range n, ENNReal.ofReal (p - (p + h) * r) * X t +
            (A + ENNReal.ofReal (w * z / (1 - r) ^ 2)) := by ring
  have hIP : ENNReal.ofReal (∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P) = Pl := by
    rw [hPl]
    exact ofReal_integral_eq_lintegral_ofReal hPint (ae_of_all _ hPnn)
  have hPI0 : 0 ≤ ∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P :=
    integral_nonneg hPnn
  rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hB0) (mul_nonneg hw hPI0),
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_mul hw, hIP]
  rw [hA] at key3
  exact key3

/-! ### From finite horizons to long-run averages -/

lemma le_limsup_of_lower (A : ℕ → ℝ≥0∞) (c : ℕ → ℝ) (c0 K : ℝ)
    (hc : Tendsto c atTop (nhds c0))
    (h : ∀ n : ℕ, ENNReal.ofReal (n * c n) ≤ A n + ENNReal.ofReal K) :
    ENNReal.ofReal c0 ≤ limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * A n) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  have h1 : ∀ᶠ n in atTop, c0 - ε / 2 < c n :=
    hc.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K / ε)
  have h2 : ∀ᶠ n : ℕ in atTop, N + 1 ≤ n := eventually_ge_atTop _
  rw [← tsub_le_iff_right]
  refine le_limsup_of_frequently_le ((h1.and h2).mono fun n hn => ?_).frequently
    (by isBoundedDefault)
  obtain ⟨hn1, hn2⟩ := hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rw [tsub_le_iff_right]
  have e1 : ENNReal.ofReal (c n) = (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (n * c n) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel hn0 hnt, one_mul]
  have e2 : (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal K ≤ ENNReal.ofReal (ε / 2) := by
    rw [ENNReal.inv_mul_le_iff hn0 hnt, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    apply ENNReal.ofReal_le_ofReal
    have : 2 * K / ε < n := lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n by omega))
    rw [div_lt_iff₀ hε'] at this
    nlinarith
  calc ENNReal.ofReal c0 ≤ ENNReal.ofReal (c n + ε / 2) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (c n) + ENNReal.ofReal (ε / 2) := ENNReal.ofReal_add_le
    _ = (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (n * c n) + ENNReal.ofReal (ε / 2) := by rw [e1]
    _ ≤ (n : ℝ≥0∞)⁻¹ * (A n + ENNReal.ofReal K) + ENNReal.ofReal (ε / 2) := by
        gcongr
        exact h n
    _ = (n : ℝ≥0∞)⁻¹ * A n + (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal K + ENNReal.ofReal (ε / 2) := by
        rw [mul_add]
    _ ≤ (n : ℝ≥0∞)⁻¹ * A n + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
    _ = (n : ℝ≥0∞)⁻¹ * A n + ε := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
          ENNReal.ofReal_coe_nnreal]

lemma pack_mono (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) {n n' : ℕ} (hn : n ≤ n') :
    packing m n d y ≤ packing m n' d y := by
  obtain ⟨J, hJ, e⟩ := packing_attained m n hm d y
  rw [e]
  refine le_packing hm d y ?_
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  exact ⟨fun i hi => le_trans (hJ'.1 i hi) hn, hJ'.2⟩

/-- Positive expiry in period `k` needs a complete lifetime window ending at `k` whose demand
falls short of the base stock. -/
lemma fg_pos_window (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (k : ℕ)
    (hpos : 0 < fg m d s k) :
    m ≤ k + 1 ∧ ∑ j ∈ Finset.range m, d (k + 1 - m + j) < s := by
  unfold fg at hpos
  rcases Nat.lt_or_ge (k + 1) m with hk | hk
  · rw [(packing_recursion m hm d).1 _ (k + 1) hk,
      (packing_recursion m hm d).1 _ k (by omega)] at hpos
    simp at hpos
  · refine ⟨hk, ?_⟩
    have e := (packing_recursion m hm d).2.1 (fun _ => s) (k + 1) hk
    rw [show k + 1 - 1 = k by omega] at e
    have hmono := pack_mono m hm d (fun _ => s) (show k + 1 - m ≤ k by omega)
    have e2 : packing m (k + 1) d (fun _ => s) = packing m (k + 1 - m) d (fun _ => s) +
        windowSurplus m d (fun _ => s) (k + 1 - m) := by
      rw [e]
      apply max_eq_right
      by_contra hne
      push_neg at hne
      rw [e, max_eq_left hne.le] at hpos
      linarith
    simp only [windowSurplus] at e2
    linarith

lemma ak_le_short {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m : ℕ)
    (hm : 1 ≤ m) (s : ℝ) (k : ℕ) :
    ak μ m s ipos k ≤ (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < s}).toReal := by
  unfold ak
  rw [← integral_path0 S (fun c => ipos (fg m c s k)) (ipos_meas.comp (fg_meas m hm s k))]
  have hZm : ∀ a : ℕ, Measurable (fun ω => ∑ j ∈ Finset.range m, S.D (j + a) ω) := fun a =>
    Finset.measurable_sum _ fun j _ => demand_meas S (j + a)
  have hset : ∀ a : ℕ, S.P {ω | ∑ j ∈ Finset.range m, S.D (j + a) ω < s} =
      (Measure.infinitePi fun _ : ℕ => μ) {c | ∑ j ∈ Finset.range m, c j < s} := by
    intro a
    have hA : MeasurableSet {c : ℕ → ℝ | ∑ j ∈ Finset.range m, c j < s} :=
      measurableSet_lt (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
        measurable_const
    rw [← demand_law_shift S a, Measure.map_apply
      (measurable_pi_lambda _ fun i => demand_meas S (i + a)) hA]
    rfl
  have h0 : S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < s} =
      (Measure.infinitePi fun _ : ℕ => μ) {c | ∑ j ∈ Finset.range m, c j < s} := by
    simpa using hset 0
  rcases Nat.lt_or_ge (k + 1) m with hk | hk
  · have hz : ∀ ω, ipos (fg m (fun i => S.D i ω) s k) = 0 := fun ω => by
      unfold ipos
      rw [if_neg]
      intro h
      exact absurd (fg_pos_window m hm _ s k h).1 (by omega)
    simp only [hz, integral_zero]
    exact ENNReal.toReal_nonneg
  · have hB : MeasurableSet {ω | ∑ j ∈ Finset.range m, S.D (j + (k + 1 - m)) ω < s} :=
      measurableSet_lt (hZm _) measurable_const
    have hle : ∀ ω, ipos (fg m (fun i => S.D i ω) s k) ≤
        Set.indicator {ω | ∑ j ∈ Finset.range m, S.D (j + (k + 1 - m)) ω < s} 1 ω := by
      intro ω
      unfold ipos
      split_ifs with hp
      · obtain ⟨-, hw⟩ := fg_pos_window m hm _ s k hp
        rw [Set.indicator_of_mem]
        · rfl
        · show ∑ j ∈ Finset.range m, S.D (j + (k + 1 - m)) ω < s
          simpa [add_comm] using hw
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    calc ∫ ω, ipos (fg m (fun i => S.D i ω) s k) ∂S.P
        ≤ ∫ ω, Set.indicator {ω | ∑ j ∈ Finset.range m, S.D (j + (k + 1 - m)) ω < s} 1 ω
          ∂S.P :=
          integral_mono (int_bdd (ipos_meas.comp ((fg_meas m hm s k).comp
            (measurable_pi_lambda _ fun i => demand_meas S i))) 1 (fun _ => ipos_nonneg _)
            (fun _ => ipos_le _)) ((integrable_const (1 : ℝ)).indicator hB) hle
      _ = (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < s}).toReal := by
          rw [integral_indicator_one hB, Measure.real, hset, h0]

/-- Sufficiency: with `w b(z) ≤ p - (p + h) P(D < z)`, no policy beats the newsvendor target. -/
lemma suff {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (L r : ℝ) (hr : r = (μ (Set.Iio (nvTarget μ h p))).toReal) (hr1 : r < 1)
    (hL0 : 0 ≤ L)
    (hbd : ∀ k, |ak μ m (nvTarget μ h p) ipos k - L| ≤ 1 * r ^ k / (1 - r))
    (hrate : w * L ≤ p - (p + h) * r) (W : ℝ)
    (hW : Tendsto (fun n : ℕ => (∫ c, packing m n c (fun _ => nvTarget μ h p)
      ∂(Measure.infinitePi fun _ : ℕ => μ)) / n) atTop (nhds W))
    (S : DemandEnv μ) (π : Policy S) :
    ENNReal.ofReal (mismatch μ h p (nvTarget μ h p) + w * W) ≤ avgCost S m h p w π.y := by
  have hI : ∀ n, ∫ ω, packing m n (fun k => S.D k ω) (fun _ => nvTarget μ h p) ∂S.P =
      ∫ c, packing m n c (fun _ => nvTarget μ h p) ∂(Measure.infinitePi fun _ : ℕ => μ) :=
    fun n => integral_path0 S (fun c => packing m n c (fun _ => nvTarget μ h p))
      (pack_meas hm (fun k (c : ℕ → ℝ) => c k) (fun k => measurable_pi_apply k) _ n)
  unfold avgCost
  refine le_limsup_of_lower _ (fun n => mismatch μ h p (nvTarget μ h p) +
    w * ((∫ c, packing m n c (fun _ => nvTarget μ h p)
      ∂(Measure.infinitePi fun _ : ℕ => μ)) / n)) _ (w * nvTarget μ h p / (1 - r) ^ 2)
    (tendsto_const_nhds.add (hW.const_mul w)) (fun n => ?_)
  have hb := suff_bound hμ hint m hm hh hp hw L r hr hr1 hL0 hbd hrate S π n
  rw [hI] at hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    convert hb using 2
    field_simp

/-! ### Necessity: pathwise facts for the perturbed policy -/

lemma gain_dual (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (t : ℕ) (ht : t + m ≤ L) :
    s - ∑ j ∈ Finset.range m, d (t + j) ≤ ∑ j ∈ Finset.range m, gain m L d s (t + j) := by
  have hlt : m ≤ L - t := by omega
  have e := (packing_recursion m hm (rev L d)).2.1 (fun _ => s) (L - t) hlt
  have hge : packing m (L - t - m) (rev L d) (fun _ => s) +
      windowSurplus m (rev L d) (fun _ => s) (L - t - m) ≤
        packing m (L - t) (rev L d) (fun _ => s) := by
    rw [e]
    exact le_max_right _ _
  have htel : ∑ j ∈ Finset.range m, gain m L d s (t + j) =
      packing m (L - t) (rev L d) (fun _ => s) -
        packing m (L - (t + m)) (rev L d) (fun _ => s) := by
    have h1 := Finset.sum_range_sub' (fun j => packing m (L - (t + j)) (rev L d) (fun _ => s)) m
    simp only [add_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gain, Nat.add_assoc]
  have e5 : ∑ j ∈ Finset.range m, rev L d (L - t - m + j) =
      ∑ j ∈ Finset.range m, d (t + j) := by
    rw [← Finset.sum_range_reflect (fun j => d (t + j)) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    show d (L - 1 - (L - t - m + j)) = d (t + (m - 1 - j))
    congr 1
    omega
  rw [htel, show L - (t + m) = L - t - m by omega]
  simp only [windowSurplus] at hge
  rw [e5] at hge
  linarith

lemma sum_windows_le (m n : ℕ) (J : Finset ℕ) (hJ : J ∈ windowCollections m n) (f : ℕ → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ i ∈ J, ∑ k ∈ Finset.range m, f (i + k) ≤ ∑ a ∈ Finset.range n, f a := by
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  have e : ∀ i, ∑ k ∈ Finset.range m, f (i + k) = ∑ a ∈ Finset.Ico i (i + m), f a := fun i => by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp_rw [e]
  have hdisj : (J : Set ℕ).PairwiseDisjoint (fun i => Finset.Ico i (i + m)) := by
    intro i hi j hj hij
    show Disjoint (Finset.Ico i (i + m)) (Finset.Ico j (j + m))
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_Ico] at ha hb
    rcases lt_or_gt_of_ne hij with h | h
    · have := hJ'.2 i hi j hj h
      omega
    · have := hJ'.2 j hj i hi h
      omega
  rw [← Finset.sum_biUnion hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨i, hi, ha⟩ := ha
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_range]
    have := hJ'.1 i hi
    omega
  · intro a _ _
    exact hf a

/-- Lowering the request by `u` on the first day of each clearing cycle lowers the packing value
by at least `min u` of the backward gain on those days. -/
lemma pack_pert_le (m n : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (z u : ℝ)
    (hu : 0 ≤ u) (σ : ℕ → ℝ) (hσ01 : ∀ t, σ t = 0 ∨ σ t = 1)
    (hσ : ∀ t, σ (t + 1) = 1 → z ≤ d t) :
    packing m n d (fun t => z - u * σ t) ≤
      ∑ a ∈ Finset.range n, (gain m n d z a - σ a * min u (gain m n d z a)) := by
  have hG0 : ∀ a, 0 ≤ gain m n d z a := fun a => gain_nonneg m n hm d z a
  have hG'0 : ∀ a, 0 ≤ gain m n d z a - σ a * min u (gain m n d z a) := fun a => by
    rcases hσ01 a with h | h <;> rw [h]
    · simp only [zero_mul, sub_zero]
      exact hG0 a
    · have := min_le_right u (gain m n d z a)
      linarith
  obtain ⟨J, hJ, e⟩ := packing_attained m n hm d (fun t => z - u * σ t)
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  rw [e]
  have hwin : ∀ i ∈ J, windowSurplus m d (fun t => z - u * σ t) i ≤
      ∑ k ∈ Finset.range m,
        (gain m n d z (i + k) - σ (i + k) * min u (gain m n d z (i + k))) := by
    intro i hi
    have him := hJ'.1 i hi
    have hdual := gain_dual m n hm d z i him
    have hσi : 0 ≤ σ i := by rcases hσ01 i with h | h <;> rw [h] <;> norm_num
    simp only [windowSurplus]
    by_cases hA : ∃ k ∈ Finset.Ico 1 m, σ (i + k) = 1
    · obtain ⟨k, hk, hσk⟩ := hA
      rw [Finset.mem_Ico] at hk
      have hdk : z ≤ d (i + (k - 1)) :=
        hσ (i + (k - 1)) (by rw [show i + (k - 1) + 1 = i + k by omega]; exact hσk)
      have hsum : d (i + (k - 1)) ≤ ∑ j ∈ Finset.range m, d (i + j) :=
        Finset.single_le_sum (f := fun j => d (i + j)) (fun j _ => hd _)
          (Finset.mem_range.2 (by omega))
      have h1 : 0 ≤ u * σ i := mul_nonneg hu hσi
      have h2 : 0 ≤ ∑ k ∈ Finset.range m,
          (gain m n d z (i + k) - σ (i + k) * min u (gain m n d z (i + k))) :=
        Finset.sum_nonneg fun k _ => hG'0 (i + k)
      linarith
    · push_neg at hA
      have hsplit : ∑ k ∈ Finset.range m,
          (gain m n d z (i + k) - σ (i + k) * min u (gain m n d z (i + k))) =
          ∑ k ∈ Finset.range m, gain m n d z (i + k) - σ i * min u (gain m n d z i) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k hk hk0
          have h0 : σ (i + k) = 0 := (hσ01 (i + k)).resolve_right
            (hA k (Finset.mem_Ico.2 ⟨by omega, Finset.mem_range.1 hk⟩))
          rw [h0, zero_mul]
        · intro h
          exact absurd (Finset.mem_range.2 (by omega)) h
      rw [hsplit]
      have h3 : σ i * min u (gain m n d z i) ≤ u * σ i := by
        rcases hσ01 i with h | h <;> rw [h]
        · simp
        · simp only [one_mul, mul_one]
          exact min_le_left _ _
      linarith
  calc ∑ i ∈ J, windowSurplus m d (fun t => z - u * σ t) i
      ≤ ∑ i ∈ J, ∑ k ∈ Finset.range m,
          (gain m n d z (i + k) - σ (i + k) * min u (gain m n d z (i + k))) :=
        Finset.sum_le_sum hwin
    _ ≤ ∑ a ∈ Finset.range n, (gain m n d z a - σ a * min u (gain m n d z a)) :=
        sum_windows_le m n J hJ (fun a => gain m n d z a - σ a * min u (gain m n d z a)) hG'0

lemma stock_eq_max (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    stockAfterOrder m d y t = max (∑ k ∈ Finset.range m, preInv m d y t k) (y t) := by
  unfold stockAfterOrder postInv postOrder
  have e : ∀ k ∈ Finset.range m, (if k = m - 1 then preInv m d y t k +
      max 0 (y t - ∑ j ∈ Finset.range m, preInv m d y t j) else preInv m d y t k) =
      preInv m d y t k + (if k = m - 1 then
        max 0 (y t - ∑ j ∈ Finset.range m, preInv m d y t j) else 0) := by
    intro k _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 (by omega))]
  rcases le_total (y t) (∑ j ∈ Finset.range m, preInv m d y t j) with h | h
  · rw [max_eq_left (by linarith), max_eq_left h]
    ring
  · rw [max_eq_right (by linarith), max_eq_right h]
    ring

lemma carry_next_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) (hd : 0 ≤ d t) :
    ∑ k ∈ Finset.range m, preInv m d y (t + 1) k ≤ max 0 (stockAfterOrder m d y t - d t) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hv : ∀ k, 0 ≤ postInv (m' + 1) d y t k := postOrder_nonneg (preInv_nonneg _ d y t) _
  have hsl := sum_leftover hv hd (m' + 1)
  have e1 : ∑ k ∈ Finset.range (m' + 1), preInv (m' + 1) d y (t + 1) k =
      ∑ k ∈ Finset.range m', leftover (postInv (m' + 1) d y t) (d t) (k + 1) := by
    rw [Finset.sum_range_succ]
    have hlast : preInv (m' + 1) d y (t + 1) m' = 0 := by
      show ageStock (m' + 1) (postOrder (m' + 1) (preInv (m' + 1) d y t) (y t)) (d t) m' = 0
      rw [ageStock, if_neg (by omega)]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    show ageStock (m' + 1) (postOrder (m' + 1) (preInv (m' + 1) d y t) (y t)) (d t) k = _
    rw [ageStock, if_pos (by omega)]
    rfl
  have e2 : ∑ k ∈ Finset.range (m' + 1), leftover (postInv (m' + 1) d y t) (d t) k =
      leftover (postInv (m' + 1) d y t) (d t) 0 +
        ∑ k ∈ Finset.range m', leftover (postInv (m' + 1) d y t) (d t) (k + 1) :=
    by rw [Finset.sum_range_succ']; ring
  have h0 := leftover_nonneg hv (d t) 0
  rw [e1]
  have hst : stockAfterOrder (m' + 1) d y t = ∑ k ∈ Finset.range (m' + 1), postInv (m' + 1) d y t k :=
    rfl
  rw [hst, ← hsl]
  linarith

/-- The perturbed request: `z - u` on the first day of each clearing cycle and `z` otherwise. -/
noncomputable def sigd (z : ℝ) (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => ind z (d t)

lemma sigd_01 (z : ℝ) (d : ℕ → ℝ) (t : ℕ) : sigd z d t = 0 ∨ sigd z d t = 1 := by
  cases t with
  | zero => right; rfl
  | succ t =>
    show ind z (d t) = 0 ∨ ind z (d t) = 1
    unfold ind
    split_ifs
    · right; rfl
    · left; rfl

lemma sigd_clear (z : ℝ) (d : ℕ → ℝ) (t : ℕ) (h : sigd z d (t + 1) = 1) : z ≤ d t := by
  change ind z (d t) = 1 at h
  unfold ind at h
  split_ifs at h with hz
  · exact hz
  · norm_num at h

/-- Under the perturbed policy the store always reaches its request. -/
lemma pert_stock (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (z u : ℝ) (hu : 0 ≤ u)
    (huz : u ≤ z) (t : ℕ) :
    stockAfterOrder m d (fun k => z - u * sigd z d k) t = z - u * sigd z d t := by
  have hy : ∀ k, 0 ≤ z - u * sigd z d k ∧ z - u * sigd z d k ≤ z := fun k => by
    rcases sigd_01 z d k with h | h <;> rw [h] <;> constructor <;> nlinarith
  have hinv : ∀ t, ∑ k ∈ Finset.range m, preInv m d (fun k => z - u * sigd z d k) t k ≤
      z - u * sigd z d t := by
    intro t
    induction t with
    | zero => simp only [preInv, Finset.sum_const_zero]; exact (hy 0).1
    | succ t ih =>
      have hc := carry_next_le m hm d (fun k => z - u * sigd z d k) t (hd t)
      rw [stock_eq_max m hm, max_eq_right ih] at hc
      rcases sigd_01 z d (t + 1) with h | h
      · rw [h, mul_zero, sub_zero]
        refine hc.trans (max_le (by linarith [hy t]) ?_)
        have := (hy t).2
        linarith [hd t]
      · have hzd := sigd_clear z d t h
        rw [h, mul_one]
        refine hc.trans ?_
        rw [max_eq_left (by linarith [(hy t).2])]
        linarith
  rw [stock_eq_max m hm, max_eq_right (hinv t)]

/-! ### Necessity: the cost of the perturbed policy -/

/-- Request `z - u` on the first day of each clearing cycle and `z` on every other day. -/
noncomputable def pertPolicy {μ : Measure ℝ} (S : DemandEnv μ) (z u : ℝ) : Policy S where
  y t ω := z - u * sigd z (fun k => S.D k ω) t
  adapted t := by
    cases t with
    | zero =>
      show Measurable[S.𝓕 0] (fun _ => z - u * 1)
      exact measurable_const
    | succ t =>
      show Measurable[S.𝓕 (t + 1)] (fun ω => z - u * ind z (S.D t ω))
      exact measurable_const.sub (measurable_const.mul ((measurable_ind z).comp (S.meas t)))

noncomputable def fmin (u x : ℝ) : ℝ := min u (max 0 x)

lemma fmin_meas (u : ℝ) : Measurable (fmin u) :=
  measurable_const.min (measurable_const.max measurable_id)

lemma sig_meas {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (t : ℕ) :
    Measurable (fun ω => sigd z (fun k => S.D k ω) t) := by
  cases t with
  | zero => exact measurable_const
  | succ t => exact (measurable_ind z).comp (demand_meas S t)

lemma lint_sig {μ : Measure ℝ} (S : DemandEnv μ) (z : ℝ) (t : ℕ) (ht : 1 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) t) ∂S.P = μ (Set.Ici z) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have e : (fun ω => ENNReal.ofReal (sigd z (fun k => S.D k ω) (t' + 1))) =
      Set.indicator (S.D t' ⁻¹' Set.Ici z) 1 := by
    funext ω
    show ENNReal.ofReal (ind z (S.D t' ω)) = _
    by_cases hz : z ≤ S.D t' ω
    · simp [ind, hz, Set.indicator_apply]
    · simp [ind, hz, Set.indicator_apply]
  rw [e, lintegral_indicator_one (demand_meas S t' measurableSet_Ici),
    ← Measure.map_apply (demand_meas S t') measurableSet_Ici, S.law t']

lemma pert_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (u : ℝ) (hu : 0 ≤ u) (huz : u ≤ nvTarget μ h p)
    (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
      (fun k => (pertPolicy S (nvTarget μ h p) u).y k ω) t) ∂S.P ≤
    ENNReal.ofReal (n * mismatch μ h p (nvTarget μ h p) +
      (1 + (n - 1) * (μ (Set.Ici (nvTarget μ h p))).toReal) *
        (mismatch μ h p (nvTarget μ h p - u) - mismatch μ h p (nvTarget μ h p)) +
      w * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => nvTarget μ h p) ∂S.P -
      w * (μ (Set.Ici (nvTarget μ h p))).toReal *
        ∑ k ∈ Finset.range (n - 1), ak μ m (nvTarget μ h p) (fmin u) k) := by
  obtain ⟨hz0, -, -⟩ := nvTarget_spec μ hμ hh hp
  have hB0 : 0 ≤ mismatch μ h p (nvTarget μ h p) := nvCost_nonneg μ hh.le hp.le
  have hDu : 0 ≤ mismatch μ h p (nvTarget μ h p - u) - mismatch μ h p (nvTarget μ h p) := by
    have := nvCost_le_mismatch μ hμ hint hh hp (nvTarget μ h p - u)
    unfold nvCost at this
    linarith
  obtain ⟨z, hz⟩ : ∃ z, z = nvTarget μ h p := ⟨_, rfl⟩
  rw [← hz] at hz0 hB0 hDu huz ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = (μ (Set.Ici z)).toReal := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 ≤ q := by rw [hq]; exact ENNReal.toReal_nonneg
  have hqe : μ (Set.Ici z) = ENNReal.ofReal q := by
    rw [hq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  obtain ⟨Du, hDu'⟩ : ∃ Du, Du = mismatch μ h p (z - u) - mismatch μ h p z := ⟨_, rfl⟩
  rw [← hDu'] at hDu ⊢
  -- notation
  have hY : ∀ t, Measurable (fun ω => stockAfterOrder m (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) t) :=
    fun t => (meas_stock S (pertPolicy S z u) m t).mono (S.𝓕.le t) le_rfl
  have hGm : ∀ t, Measurable (fun ω => gain m n (fun k => S.D k ω) z t) := fun t =>
    gain_meas_env S m n hm z t _ fun j => demand_meas S (t + j)
  have hPm : Measurable (fun ω => packing m n (fun k => S.D k ω) (fun _ => z)) :=
    pack_meas hm (fun k ω => S.D k ω) (fun k => demand_meas S k) z n
  have hPint : Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => z)) S.P :=
    pack_integrable hm (fun k ω => S.D k ω) (fun k => demand_meas S k)
      (fun k => demand_integrable hint S k) z n
  have hPnn : ∀ ω, 0 ≤ packing m n (fun k => S.D k ω) (fun _ => z) := fun ω =>
    pack_nonneg hm _ z n
  have hlossm : ∀ t, Measurable (fun ω => lossAt h p (stockAfterOrder m (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) t) (S.D t ω)) := fun t =>
    (lossAt_meas2 h p).comp ((hY t).prodMk (demand_meas S t))
  have hlossnn : ∀ t ω, 0 ≤ lossAt h p (stockAfterOrder m (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) t) (S.D t ω) :=
    fun t ω => lossAt_nonneg hh.le hp.le _ _
  have hsfm : ∀ t, Measurable (fun ω => sigd z (fun k => S.D k ω) t *
      fmin u (gain m n (fun k => S.D k ω) z t)) := fun t =>
    (sig_meas S z t).mul ((fmin_meas u).comp (hGm t))
  have hsig0 : ∀ t ω, 0 ≤ sigd z (fun k => S.D k ω) t := fun t ω => by
    rcases sigd_01 z (fun k => S.D k ω) t with h | h <;> rw [h] <;> norm_num
  have hsfnn : ∀ t ω, 0 ≤ sigd z (fun k => S.D k ω) t *
      fmin u (gain m n (fun k => S.D k ω) z t) := fun t ω =>
    mul_nonneg (hsig0 t ω) (le_min hu (le_max_left _ _))
  -- pathwise inequality
  have hpath : ∀ᵐ ω ∂S.P, (∑ t ∈ Finset.range n, periodCost m h p w (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t) +
      w * ∑ a ∈ Finset.range n, sigd z (fun k => S.D k ω) a *
        fmin u (gain m n (fun k => S.D k ω) z a) ≤
      (∑ t ∈ Finset.range n, lossAt h p (stockAfterOrder m (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t) (S.D t ω)) +
      w * packing m n (fun k => S.D k ω) (fun _ => z) := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    have hyn : ∀ t, 0 ≤ (pertPolicy S z u).y t ω := fun t => by
      show 0 ≤ z - u * sigd z (fun k => S.D k ω) t
      rcases sigd_01 z (fun k => S.D k ω) t with h | h <;> rw [h] <;> linarith
    have hfifo := fifo_expiry_eq_packing m hm (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) hω hyn n
    have hpp := pack_pert_le m n hm (fun k => S.D k ω) hω z u hu
      (sigd z (fun k => S.D k ω)) (sigd_01 z _) (sigd_clear z _)
    have hgs := gain_sum m n hm (fun k => S.D k ω) z
    have hmin : ∀ a, min u (gain m n (fun k => S.D k ω) z a) =
        fmin u (gain m n (fun k => S.D k ω) z a) := fun a => by
      unfold fmin
      rw [max_eq_right (gain_nonneg m n hm _ z a)]
    simp_rw [hmin] at hpp
    rw [Finset.sum_sub_distrib, hgs] at hpp
    have e1 : ∑ t ∈ Finset.range n, periodCost m h p w (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t =
        ∑ t ∈ Finset.range n, lossAt h p (stockAfterOrder m (fun k => S.D k ω)
          (fun k => (pertPolicy S z u).y k ω) t) (S.D t ω) +
        w * ∑ t ∈ Finset.range n, expiry m (fun k => S.D k ω)
          (fun k => (pertPolicy S z u).y k ω) t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rfl
    have hpp' : packing m n (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) ≤
        packing m n (fun k => S.D k ω) (fun _ => z) -
          ∑ a ∈ Finset.range n, sigd z (fun k => S.D k ω) a *
            fmin u (gain m n (fun k => S.D k ω) z a) := hpp
    rw [e1, hfifo]
    have := mul_le_mul_of_nonneg_left hpp' hw
    linarith
  have hint1 := lintegral_mono_ae (hpath.mono fun ω hω => ENNReal.ofReal_le_ofReal hω)
  -- split the left side
  have hcnn : ∀ t ω, 0 ≤ periodCost m h p w (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) t :=
    fun t ω => add_nonneg (hlossnn t ω) (mul_nonneg hw (expiry_nonneg m _ _ t))
  have hL : ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, periodCost m h p w (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t) +
      w * ∑ a ∈ Finset.range n, sigd z (fun k => S.D k ω) a *
        fmin u (gain m n (fun k => S.D k ω) z a)) ∂S.P =
      (∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t) ∂S.P) +
      ENNReal.ofReal w * ∑ a ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal
        (sigd z (fun k => S.D k ω) a * fmin u (gain m n (fun k => S.D k ω) z a)) ∂S.P := by
    have e : ∀ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, periodCost m h p w
        (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t) +
        w * ∑ a ∈ Finset.range n, sigd z (fun k => S.D k ω) a *
          fmin u (gain m n (fun k => S.D k ω) z a)) =
        (∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω)
          (fun k => (pertPolicy S z u).y k ω) t)) +
        ENNReal.ofReal w * ∑ a ∈ Finset.range n, ENNReal.ofReal
          (sigd z (fun k => S.D k ω) a * fmin u (gain m n (fun k => S.D k ω) z a)) := by
      intro ω
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => hcnn t ω)
        (mul_nonneg hw (Finset.sum_nonneg fun a _ => hsfnn a ω)),
        ENNReal.ofReal_sum_of_nonneg fun t _ => hcnn t ω, ENNReal.ofReal_mul hw,
        ENNReal.ofReal_sum_of_nonneg fun a _ => hsfnn a ω]
    simp_rw [e]
    rw [lintegral_add_left (Finset.measurable_sum _ fun t _ =>
        cost_meas_env S (pertPolicy S z u) m h p w t),
      lintegral_const_mul _ (Finset.measurable_sum _ fun a _ => (hsfm a).ennreal_ofReal),
      lintegral_finsetSum _ fun a _ => (hsfm a).ennreal_ofReal]
  -- split the right side
  have hR : ∫⁻ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t)
          (S.D t ω)) + w * packing m n (fun k => S.D k ω) (fun _ => z)) ∂S.P =
      ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t)
          (S.D t ω)) ∂S.P +
      ENNReal.ofReal w * ∫⁻ ω, ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z))
        ∂S.P := by
    have e : ∀ ω, ENNReal.ofReal ((∑ t ∈ Finset.range n, lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t)
          (S.D t ω)) + w * packing m n (fun k => S.D k ω) (fun _ => z)) =
        (∑ t ∈ Finset.range n, ENNReal.ofReal (lossAt h p
          (stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t)
            (S.D t ω))) +
        ENNReal.ofReal w * ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z)) := by
      intro ω
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun t _ => hlossnn t ω)
        (mul_nonneg hw (hPnn ω)), ENNReal.ofReal_sum_of_nonneg fun t _ => hlossnn t ω,
        ENNReal.ofReal_mul hw]
    simp_rw [e]
    rw [lintegral_add_left (Finset.measurable_sum _ fun t _ => (hlossm t).ennreal_ofReal),
      lintegral_finsetSum _ fun t _ => (hlossm t).ennreal_ofReal,
      lintegral_const_mul _ hPm.ennreal_ofReal]
  rw [hL, hR] at hint1
  -- the mismatch terms
  have hloss : ∀ t, ∫⁻ ω, ENNReal.ofReal (lossAt h p (stockAfterOrder m (fun k => S.D k ω)
      (fun k => (pertPolicy S z u).y k ω) t) (S.D t ω)) ∂S.P =
      ENNReal.ofReal (mismatch μ h p z) + ENNReal.ofReal Du *
        ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) t) ∂S.P := by
    intro t
    have hind : IndepFun (fun ω => stockAfterOrder m (fun k => S.D k ω)
        (fun k => (pertPolicy S z u).y k ω) t) (S.D t) S.P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (S.indep t).symm (meas_stock S _ m t).comap_le
    have h1 := lintegral_indep (hY t) (demand_meas S t) hind _
      (lossAt_meas2 h p).ennreal_ofReal
    rw [S.law t] at h1
    rw [h1, ← lintegral_const_mul _ (sig_meas S z t).ennreal_ofReal]
    have hc : ENNReal.ofReal (mismatch μ h p z) =
        ∫⁻ _ω, ENNReal.ofReal (mismatch μ h p z) ∂S.P := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hc, ← lintegral_add_left measurable_const]
    apply lintegral_congr_ae
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    rw [mismatch_lintegral μ hint hh.le hp.le]
    have hst : stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t =
        z - u * sigd z (fun k => S.D k ω) t :=
      pert_stock m hm (fun k => S.D k ω) hω z u hu huz t
    rw [hst]
    rcases sigd_01 z (fun k => S.D k ω) t with hs | hs <;> rw [hs]
    · simp
    · rw [mul_one, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_add hB0 hDu, hDu']
      congr 1
      ring
  have hsig_sum : ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) t)
      ∂S.P = ENNReal.ofReal (1 + (n - 1) * q) := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have h0 : ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) 0) ∂S.P = 1 := by
      show ∫⁻ _ω, ENNReal.ofReal 1 ∂S.P = 1
      simp
    have hrest : ∀ t ∈ Finset.range n', ∫⁻ ω, ENNReal.ofReal
        (sigd z (fun k => S.D k ω) (t + 1)) ∂S.P = ENNReal.ofReal q := fun t _ => by
      rw [lint_sig S z (t + 1) (by omega), hqe]
    rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [show (n' : ℝ) + 1 - 1 = n' by ring, ENNReal.ofReal_add (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) hq0), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    ring
  -- the expiry savings
  have hsf : ∀ a ∈ Finset.Ico 1 n, ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) a *
      fmin u (gain m n (fun k => S.D k ω) z a)) ∂S.P =
      ENNReal.ofReal (q * ak μ m z (fmin u) (n - 1 - a)) := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hind : IndepFun (fun ω => ind z (S.D a' ω))
        (fun ω => gain m n (fun k => S.D k ω) z (a' + 1)) S.P :=
      indep_future_env S (a' + 1) (S.D a') (S.meas a') (f := ind z) (measurable_ind z)
        (fun M hM => gain_meas_env S m n hm z (a' + 1) M hM)
    have hind2 : IndepFun (fun ω => ENNReal.ofReal (ind z (S.D a' ω)))
        (fun ω => ENNReal.ofReal (fmin u (gain m n (fun k => S.D k ω) z (a' + 1)))) S.P :=
      hind.comp ENNReal.measurable_ofReal (ENNReal.measurable_ofReal.comp (fmin_meas u))
    have hm1 : Measurable (fun ω => ENNReal.ofReal (ind z (S.D a' ω))) :=
      ((measurable_ind z).comp (demand_meas S a')).ennreal_ofReal
    have hm2 : Measurable (fun ω => ENNReal.ofReal
        (fmin u (gain m n (fun k => S.D k ω) z (a' + 1)))) :=
      ((fmin_meas u).comp (hGm (a' + 1))).ennreal_ofReal
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm1 hm2 hind2
    simp only [Pi.mul_apply] at hmul
    have e : ∀ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) (a' + 1) *
        fmin u (gain m n (fun k => S.D k ω) z (a' + 1))) =
        ENNReal.ofReal (ind z (S.D a' ω)) *
          ENNReal.ofReal (fmin u (gain m n (fun k => S.D k ω) z (a' + 1))) := fun ω =>
      ENNReal.ofReal_mul (hsig0 (a' + 1) ω)
    simp_rw [e]
    rw [hmul]
    have h1 : ∫⁻ ω, ENNReal.ofReal (ind z (S.D a' ω)) ∂S.P = ENNReal.ofReal q := by
      rw [← hqe]
      exact lint_sig S z (a' + 1) (by omega)
    have hfi : Integrable (fun ω => fmin u (gain m n (fun k => S.D k ω) z (a' + 1))) S.P :=
      int_bdd ((fmin_meas u).comp (hGm (a' + 1))) u (fun _ => le_min hu (le_max_left _ _))
        (fun _ => min_le_left _ _)
    have h2 : ∫⁻ ω, ENNReal.ofReal (fmin u (gain m n (fun k => S.D k ω) z (a' + 1))) ∂S.P =
        ENNReal.ofReal (ak μ m z (fmin u) (n - 1 - (a' + 1))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hfi
        (ae_of_all _ fun _ => le_min hu (le_max_left _ _)),
        integral_gain S m hm z (fmin u) (fmin_meas u) n (a' + 1) (by omega)]
    rw [h1, h2, ← ENNReal.ofReal_mul hq0]
  have hak0 : ∀ k, 0 ≤ ak μ m z (fmin u) k := fun k =>
    ak_nonneg μ m z (fmin u) (fun x => le_min hu (le_max_left _ _)) k
  have hsum3 : ENNReal.ofReal (q * ∑ k ∈ Finset.range (n - 1), ak μ m z (fmin u) k) ≤
      ∑ a ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) a *
        fmin u (gain m n (fun k => S.D k ω) z a)) ∂S.P := by
    calc ENNReal.ofReal (q * ∑ k ∈ Finset.range (n - 1), ak μ m z (fmin u) k)
        = ∑ a ∈ Finset.Ico 1 n, ENNReal.ofReal (q * ak μ m z (fmin u) (n - 1 - a)) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg hq0 (hak0 k),
            Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          congr 3
          omega
      _ = ∑ a ∈ Finset.Ico 1 n, ∫⁻ ω, ENNReal.ofReal (sigd z (fun k => S.D k ω) a *
            fmin u (gain m n (fun k => S.D k ω) z a)) ∂S.P :=
          (Finset.sum_congr rfl hsf).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun a ha => Finset.mem_range.2 (Finset.mem_Ico.1 ha).2) (fun _ _ _ => zero_le)
  -- combine
  have hIP : ENNReal.ofReal (∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P) =
      ∫⁻ ω, ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z)) ∂S.P :=
    ofReal_integral_eq_lintegral_ofReal hPint (ae_of_all _ hPnn)
  have hPI0 : 0 ≤ ∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P := integral_nonneg hPnn
  have hX0 : 0 ≤ w * q * ∑ k ∈ Finset.range (n - 1), ak μ m z (fmin u) k :=
    mul_nonneg (mul_nonneg hw hq0) (Finset.sum_nonneg fun k _ => hak0 k)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcoef : 0 ≤ 1 + ((n : ℝ) - 1) * q := by nlinarith
  have hRHS : ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (lossAt h p
        (stockAfterOrder m (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t)
          (S.D t ω)) ∂S.P +
      ENNReal.ofReal w * ∫⁻ ω, ENNReal.ofReal (packing m n (fun k => S.D k ω) (fun _ => z))
        ∂S.P = ENNReal.ofReal (n * mismatch μ h p z + (1 + (n - 1) * q) * Du +
          w * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P) := by
    simp_rw [hloss]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, hsig_sum, ← hIP]
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (Nat.cast_nonneg n) hB0)
        (mul_nonneg hcoef hDu)) (mul_nonneg hw hPI0),
      ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hB0) (mul_nonneg hcoef hDu),
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_mul hcoef,
      ENNReal.ofReal_mul hw]
    ring
  have hLHS : (∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (periodCost m h p w
      (fun k => S.D k ω) (fun k => (pertPolicy S z u).y k ω) t) ∂S.P) +
      ENNReal.ofReal (w * q * ∑ k ∈ Finset.range (n - 1), ak μ m z (fmin u) k) ≤
      ENNReal.ofReal (n * mismatch μ h p z + (1 + (n - 1) * q) * Du +
          w * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P) := by
    rw [← hRHS]
    refine le_trans ?_ hint1
    gcongr
    rw [mul_assoc, ENNReal.ofReal_mul hw]
    gcongr
  rw [ENNReal.ofReal_sub _ hX0]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hLHS

lemma limsup_le_of_upper (A : ℕ → ℝ≥0∞) (c : ℕ → ℝ) (c0 : ℝ)
    (hc : Tendsto c atTop (nhds c0))
    (h : ∀ n : ℕ, 1 ≤ n → A n ≤ ENNReal.ofReal (n * c n)) :
    limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * A n) atTop ≤ ENNReal.ofReal c0 := by
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞)⁻¹ * A n ≤ ENNReal.ofReal (c n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    calc (n : ℝ≥0∞)⁻¹ * A n ≤ (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (n * c n) := by
          gcongr
          exact h n hn
      _ = ENNReal.ofReal (c n) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ← mul_assoc,
            ENNReal.inv_mul_cancel hn0 hnt, one_mul]
  calc limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * A n) atTop
      ≤ limsup (fun n : ℕ => ENNReal.ofReal (c n)) atTop := limsup_le_limsup h2
    _ = ENNReal.ofReal c0 := (ENNReal.tendsto_ofReal hc).limsup_eq

/-- A positive random variable is at least some fixed size with probability close to that
of being positive. -/
lemma exists_u0 {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F : Ω → ℝ) (hF : Measurable F) (ε : ℝ) (hε : 0 < ε) :
    ∃ u0 : ℝ, 0 < u0 ∧ (ν {c | 0 < F c}).toReal - ε < (ν {c | u0 ≤ F c}).toReal := by
  have hmono : Monotone (fun j : ℕ => {c : Ω | 1 / ((j : ℝ) + 1) ≤ F c}) := by
    intro i j hij c hc
    simp only [Set.mem_setOf_eq] at hc ⊢
    refine le_trans ?_ hc
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  have hunion : (⋃ j : ℕ, {c : Ω | 1 / ((j : ℝ) + 1) ≤ F c}) = {c | 0 < F c} := by
    ext c
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨j, hj⟩
      exact lt_of_lt_of_le (by positivity) hj
    · intro hc
      obtain ⟨j, hj⟩ := exists_nat_gt (1 / F c)
      refine ⟨j, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hc] at hj
      nlinarith
  have hlim := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hunion] at hlim
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hlim
  obtain ⟨j, hj⟩ := (hlim'.eventually (lt_mem_nhds (show (ν {c | 0 < F c}).toReal - ε <
    (ν {c | 0 < F c}).toReal by linarith))).exists
  exact ⟨1 / ((j : ℝ) + 1), by positivity, hj⟩

/-- `P(D ≤ z - u)` approaches `P(D < z)` as `u` decreases to zero. -/
lemma exists_u1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (z ε : ℝ) (hε : 0 < ε) :
    ∃ u1 : ℝ, 0 < u1 ∧ (μ (Set.Iio z)).toReal - ε < (μ (Set.Iic (z - u1))).toReal := by
  have hmono : Monotone (fun j : ℕ => Set.Iic (z - 1 / ((j : ℝ) + 1))) := by
    intro i j hij
    apply Set.Iic_subset_Iic.2
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by gcongr
    linarith
  have hunion : (⋃ j : ℕ, Set.Iic (z - 1 / ((j : ℝ) + 1))) = Set.Iio z := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨j, hj⟩
      have : 0 < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨j, hj⟩ := exists_nat_gt (1 / (z - x))
      refine ⟨j, ?_⟩
      have hzx : 0 < z - x := by linarith
      rw [div_lt_iff₀ hzx] at hj
      have : 1 / ((j : ℝ) + 1) ≤ z - x := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hunion] at hlim
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim
  obtain ⟨j, hj⟩ := (hlim'.eventually (lt_mem_nhds (show (μ (Set.Iio z)).toReal - ε <
    (μ (Set.Iio z)).toReal by linarith))).exists
  exact ⟨1 / ((j : ℝ) + 1), by positivity, hj⟩

lemma ak_fmin_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) (z u u0 : ℝ)
    (hu : 0 < u) (huu0 : u ≤ u0) (k : ℕ) :
    u * ((Measure.infinitePi fun _ : ℕ => μ) {c | u0 ≤ fg m c z k}).toReal ≤
      ak μ m z (fmin u) k := by
  have hfgm : Measurable (fun c : ℕ → ℝ => fg m c z k) := fg_meas m hm z k
  have hAm : MeasurableSet {c : ℕ → ℝ | u0 ≤ fg m c z k} :=
    measurableSet_le measurable_const hfgm
  unfold ak
  rw [← smul_eq_mul, ← Measure.real, ← integral_indicator_one hAm, ← integral_smul]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hAm |>.smul u) ?_ ?_
  · exact int_bdd ((fmin_meas u).comp hfgm) u (fun _ => le_min hu.le (le_max_left _ _))
      (fun _ => min_le_left _ _)
  · intro c
    dsimp only
    by_cases hc : c ∈ {c : ℕ → ℝ | u0 ≤ fg m c z k}
    · rw [Set.indicator_of_mem hc, Pi.one_apply, smul_eq_mul, mul_one]
      simp only [Set.mem_setOf_eq] at hc
      unfold fmin
      rw [min_eq_left]
      exact le_max_of_le_right (le_trans huu0 hc)
    · rw [Set.indicator_of_notMem hc, smul_zero]
      exact le_min hu.le (le_max_left _ _)

lemma left_slope (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) {h p : ℝ}
    (hh : 0 < h) (hp : 0 < p) (z u : ℝ) :
    mismatch μ h p (z - u) - mismatch μ h p z ≤
      u * (p - (p + h) * (μ (Set.Iic (z - u))).toReal) := by
  have h1 := mismatch_sub_ge μ hint hh.le hp.le z (z - u) (Set.Iic (z - u))
    measurableSet_Iic (fun x => sub_ge_Iic hh.le hp.le z (z - u) x)
  rw [Measure.real, show z - (z - u) = u by ring] at h1
  have e : u * ((h + p) * (μ (Set.Iic (z - u))).toReal - p) =
      -(u * (p - (p + h) * (μ (Set.Iic (z - u))).toReal)) := by ring
  rw [e] at h1
  linarith

/-- Necessity: when `w b(z)` exceeds the net marginal saving, lowering the target on the first
day of each clearing cycle by a small `u` makes the expiry saving exceed the mismatch increase. -/
lemma nec_gap {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (z : ℝ) (hz : 0 < z) (S : DemandEnv μ) (L r : ℝ)
    (hr : r = (μ (Set.Iio z)).toReal) (hr1 : r < 1)
    (hbd : ∀ k, |ak μ m z ipos k - L| ≤ 1 * r ^ k / (1 - r))
    (hrate0 : 0 ≤ p - (p + h) * r) (hrate : p - (p + h) * r < w * L) :
    ∃ u φ : ℝ, 0 < u ∧ u ≤ z ∧ Tendsto (ak μ m z (fmin u)) atTop (nhds φ) ∧
      (∀ k, |ak μ m z (fmin u) k - φ| ≤ u * r ^ k / (1 - r)) ∧
      mismatch μ h p (z - u) - mismatch μ h p z - w * φ < 0 := by
  have hr0 : 0 ≤ r := by rw [hr]; exact ENNReal.toReal_nonneg
  have h1r : 0 < 1 - r := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = w * L - (p - (p + h) * r) := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  have hw0 : 0 < w := by
    rcases hw.lt_or_eq with hw' | hw'
    · exact hw'
    · exfalso
      rw [← hw', zero_mul] at hrate
      linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Δ / (3 * w) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hwδ : w * δ = Δ / 3 := by rw [hδ]; field_simp
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, r ^ k0 < δ * (1 - r) / 3 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).eventually
      (gt_mem_nhds (by positivity))).exists
  have hk0' : r ^ k0 / (1 - r) < δ / 3 := by
    rw [div_lt_iff₀ h1r]
    linarith
  have hL2 := (abs_le.1 (hbd k0)).1
  rw [one_mul] at hL2
  -- positive expiry of a fixed size
  obtain ⟨u0, hu00, hu0⟩ := exists_u0 (Measure.infinitePi fun _ : ℕ => μ)
    (fun c => fg m c z k0) (fg_meas m hm z k0) (δ / 3) (by positivity)
  have hposν : ((Measure.infinitePi fun _ : ℕ => μ) {c | 0 < fg m c z k0}).toReal =
      ak μ m z ipos k0 := by
    rw [prob_pos (fun c => fg m c z k0) (fg_meas m hm z k0),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => ipos_nonneg _)]
    rfl
  rw [hposν] at hu0
  -- the left slope of the mismatch cost
  have hph : 0 < p + h := by linarith
  obtain ⟨u1, hu10, hu1⟩ := exists_u1 μ z (Δ / (3 * (p + h))) (by positivity)
  rw [← hr] at hu1
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = min (min u0 u1) z := ⟨_, rfl⟩
  have hu0' : 0 < u := by rw [hu]; exact lt_min (lt_min hu00 hu10) hz
  have huz : u ≤ z := by rw [hu]; exact min_le_right _ _
  have hu_u0 : u ≤ u0 := by rw [hu]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hu_u1 : u ≤ u1 := by rw [hu]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hDu : mismatch μ h p (z - u) - mismatch μ h p z ≤ u * (p - (p + h) * r) + u * (Δ / 3) := by
    have h1 := left_slope μ hint hh hp z u
    have h2 : (μ (Set.Iic (z - u1))).toReal ≤ (μ (Set.Iic (z - u))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.2 (by linarith)))
    have h3 : (p + h) * (r - Δ / (3 * (p + h))) ≤ (p + h) * (μ (Set.Iic (z - u))).toReal := by
      gcongr
      linarith
    have h4 : (p + h) * (r - Δ / (3 * (p + h))) = (p + h) * r - Δ / 3 := by field_simp
    rw [h4] at h3
    have h5 : u * (p - (p + h) * (μ (Set.Iic (z - u))).toReal) ≤
        u * (p - (p + h) * r) + u * (Δ / 3) := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hu0'.le
      linarith
    linarith
  -- the expiry saving
  have hr1' : (μ (Set.Iio z)).toReal < 1 := by rw [← hr]; exact hr1
  obtain ⟨φ, hφlim, hφbd⟩ := ak_lim hμ S m hm z (fmin u) (fmin_meas u) u
    (fun x => le_min hu0'.le (le_max_left _ _)) (fun x => min_le_left _ _) hr1'
  rw [← hr] at hφbd
  refine ⟨u, φ, hu0', huz, hφlim, hφbd, ?_⟩
  have hak := ak_fmin_ge μ m hm z u u0 hu0' hu_u0 k0
  have hφ2 := (abs_le.1 (hφbd k0)).2
  have e1 : u * r ^ k0 / (1 - r) ≤ u * (δ / 3) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hk0'.le hu0'.le
  have e2 : u * (ak μ m z ipos k0 - δ / 3) ≤
      u * ((Measure.infinitePi fun _ : ℕ => μ) {c | u0 ≤ fg m c z k0}).toReal :=
    mul_le_mul_of_nonneg_left hu0.le hu0'.le
  have e3 : u * (L - δ / 3) ≤ u * ak μ m z ipos k0 := by
    apply mul_le_mul_of_nonneg_left _ hu0'.le
    linarith
  -- φ ≥ u (L - δ)
  have hφlow : u * L - u * δ ≤ φ := by
    have f1 : u * (ak μ m z ipos k0 - δ / 3) = u * ak μ m z ipos k0 - u * (δ / 3) := by ring
    have f2 : u * (L - δ / 3) = u * L - u * (δ / 3) := by ring
    have f3 : u * δ = 3 * (u * (δ / 3)) := by ring
    linarith
  have hwφ : w * (u * L - u * δ) ≤ w * φ := mul_le_mul_of_nonneg_left hφlow hw
  have f4 : w * (u * L - u * δ) = u * (w * L) - u * (w * δ) := by ring
  have f5 : u * (w * δ) = u * (Δ / 3) := by rw [hwδ]
  have f6 : u * Δ = u * (w * L) - u * (p - (p + h) * r) := by rw [hΔ]; ring
  have f7 : 0 < u * Δ := mul_pos hu0' hΔ0
  have f8 : u * (Δ / 3) = u * Δ / 3 := by ring
  linarith

lemma ak_le_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) (s : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) (k : ℕ) :
    ak μ m s f k ≤ B := by
  unfold ak
  calc ∫ c, f (fg m c s k) ∂(Measure.infinitePi fun _ : ℕ => μ)
      ≤ ∫ _c, B ∂(Measure.infinitePi fun _ : ℕ => μ) :=
        integral_mono (int_bdd (hf.comp (fg_meas m hm s k)) B (fun _ => hf0 _) (fun _ => hfB _))
          (integrable_const B) (fun _ => hfB _)
    _ = B := by simp

/-- The perturbed policy costs strictly less than the newsvendor target in the long run. -/
lemma nec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p w : ℝ} (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (u φ r : ℝ) (hu : 0 < u) (huz : u ≤ nvTarget μ h p)
    (hr : r = (μ (Set.Iio (nvTarget μ h p))).toReal) (hr1 : r < 1)
    (hφbd : ∀ k, |ak μ m (nvTarget μ h p) (fmin u) k - φ| ≤ u * r ^ k / (1 - r))
    (hgap : mismatch μ h p (nvTarget μ h p - u) - mismatch μ h p (nvTarget μ h p) - w * φ < 0)
    (W : ℝ) (hW : Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω)
      (fun _ => nvTarget μ h p) ∂S.P) / n) atTop (nhds W))
    (hpos : 0 < mismatch μ h p (nvTarget μ h p) + w * W) :
    avgCost S m h p w (pertPolicy S (nvTarget μ h p) u).y <
      ENNReal.ofReal (mismatch μ h p (nvTarget μ h p) + w * W) := by
  have hr0 : 0 ≤ r := by rw [hr]; exact ENNReal.toReal_nonneg
  have hqr : (μ (Set.Ici (nvTarget μ h p))).toReal = 1 - r := by
    rw [hr, ← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hq0 : 0 < 1 - r := by linarith
  have hak0 : ∀ k, 0 ≤ ak μ m (nvTarget μ h p) (fmin u) k := fun k =>
    ak_nonneg μ m _ (fmin u) (fun x => le_min hu.le (le_max_left _ _)) k
  have hakB : ∀ k, ak μ m (nvTarget μ h p) (fmin u) k ≤ u := fun k =>
    ak_le_bound μ m hm _ (fmin u) (fmin_meas u) u (fun x => le_min hu.le (le_max_left _ _))
      (fun x => min_le_left _ _) k
  -- the per-period bound, divided by n
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ, c = fun n : ℕ => mismatch μ h p (nvTarget μ h p) +
      ((1 + ((n : ℝ) - 1) * (1 - r)) / n) *
        (mismatch μ h p (nvTarget μ h p - u) - mismatch μ h p (nvTarget μ h p)) +
      w * ((∫ ω, packing m n (fun k => S.D k ω) (fun _ => nvTarget μ h p) ∂S.P) / n) -
      w * (1 - r) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1),
        ak μ m (nvTarget μ h p) (fmin u) k) := ⟨_, rfl⟩
  have hbound : ∀ n : ℕ, 1 ≤ n → ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal
      (periodCost m h p w (fun k => S.D k ω)
        (fun k => (pertPolicy S (nvTarget μ h p) u).y k ω) t) ∂S.P ≤
      ENNReal.ofReal (n * c n) := by
    intro n hn
    have hb := pert_bound hμ hint m hm hh hp hw S u hu.le huz n hn
    rw [hqr] at hb
    refine hb.trans (le_of_eq ?_)
    congr 1
    rw [hcdef]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  -- limits
  have h1 : Tendsto (fun n : ℕ => (1 + ((n : ℝ) - 1) * (1 - r)) / n) atTop (nhds (1 - r)) := by
    have h := (tendsto_const_nhds (x := 1 - r)).add (tendsto_const_div_atTop_nhds_zero_nat r)
    rw [add_zero] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring
  have h3a : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      ak μ m (nvTarget μ h p) (fmin u) k) atTop (nhds φ) :=
    cesaro_geom _ φ u r hr0 hr1 hu.le hφbd
  have h3b : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ak μ m (nvTarget μ h p) (fmin u) (n - 1)) atTop
      (nhds 0) := by
    refine squeeze_zero (fun n => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (hak0 _))
      (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat u)
    rw [div_eq_mul_inv, mul_comm u]
    exact mul_le_mul_of_nonneg_left (hakB _) (inv_nonneg.2 (Nat.cast_nonneg n))
  have h3 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1),
      ak μ m (nvTarget μ h p) (fmin u) k) atTop (nhds φ) := by
    have h := h3a.sub h3b
    rw [sub_zero] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    ring
  have hc : Tendsto c atTop (nhds (mismatch μ h p (nvTarget μ h p) +
      (1 - r) * (mismatch μ h p (nvTarget μ h p - u) - mismatch μ h p (nvTarget μ h p)) +
      w * W - w * (1 - r) * φ)) := by
    rw [hcdef]
    exact ((tendsto_const_nhds.add (h1.mul_const _)).add (hW.const_mul w)).sub
      (h3.const_mul (w * (1 - r)))
  have hlim := limsup_le_of_upper _ c _ hc hbound
  unfold avgCost
  refine lt_of_le_of_lt hlim ((ENNReal.ofReal_lt_ofReal_iff hpos).2 ?_)
  nlinarith

lemma g_zero_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) {h p : ℝ}
    (hh : 0 < h) (hp : 0 < p) (z : ℝ) (h0 : mismatch μ h p z = 0) : μ (Set.Iio z) = 0 := by
  unfold mismatch at h0
  have hnn : 0 ≤ᵐ[μ] (fun x => h * max 0 (z - x) + p * max 0 (x - z)) :=
    ae_of_all _ fun x => add_nonneg (mul_nonneg hh.le (le_max_left _ _))
      (mul_nonneg hp.le (le_max_left _ _))
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (loss_integrable μ hint hh.le hp.le z)).1 h0
  have hnull := ae_iff.1 hae
  refine measure_mono_null (fun x hx => ?_) hnull
  simp only [Set.mem_Iio] at hx
  simp only [Set.mem_setOf_eq, Pi.zero_apply]
  have h1 : 0 < h * max 0 (z - x) := mul_pos hh (lt_max_of_lt_right (by linarith))
  have h2 : 0 ≤ p * max 0 (x - z) := mul_nonneg hp.le (le_max_left _ _)
  linarith

lemma short_le {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m)
    (z : ℝ) : S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < z} ≤ μ (Set.Iio z) := by
  have hsub : {ω | ∑ j ∈ Finset.range m, S.D j ω < z} ≤ᵐ[S.P] S.D 0 ⁻¹' Set.Iio z := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω hlt
    show S.D 0 ω < z
    have : S.D 0 ω ≤ ∑ j ∈ Finset.range m, S.D j ω :=
      Finset.single_le_sum (f := fun j => S.D j ω) (fun j _ => hω j)
        (Finset.mem_range.2 (by omega))
    exact lt_of_le_of_lt this hlt
  calc S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < z} ≤ S.P (S.D 0 ⁻¹' Set.Iio z) :=
        measure_mono_ae hsub
    _ = μ (Set.Iio z) := by
        rw [← Measure.map_apply (demand_meas S 0) measurableSet_Iio, S.law 0]

end NewsAux

open NewsAux in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w)
    (hz : 0 < nvTarget μ h p) (S : DemandEnv μ) :
    (avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w ↔
        w * (expiryFrequency S m (nvTarget μ h p)).toReal ≤
          p - (p + h) * (μ (Set.Iio (nvTarget μ h p))).toReal) ∧
      (w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < nvTarget μ h p}).toReal ≤
          p - (p + h) * (μ (Set.Iio (nvTarget μ h p))).toReal →
        avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w) := by
  obtain ⟨hz0, -, hzlt⟩ := nvTarget_spec μ hμ hh hp
  obtain ⟨r, hr⟩ : ∃ r, r = (μ (Set.Iio (nvTarget μ h p))).toReal := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact ENNReal.toReal_nonneg
  have hph : 0 < p + h := by linarith
  have hrp : (p + h) * r ≤ p := by
    have : μ.real (Set.Iio (nvTarget μ h p)) ≤ p / (p + h) := hzlt
    rw [Measure.real, ← hr] at this
    have := (le_div_iff₀ hph).1 this
    linarith
  have hrate0 : 0 ≤ p - (p + h) * r := by linarith
  have hr1 : r < 1 := by nlinarith
  obtain ⟨L, hLlim, hLbd⟩ := ak_lim hμ S m hm (nvTarget μ h p) ipos ipos_meas 1 ipos_nonneg
    ipos_le (by rw [← hr]; exact hr1)
  rw [← hr] at hLbd
  have hL0 : 0 ≤ L := ge_of_tendsto' hLlim fun k => ak_nonneg μ m _ ipos ipos_nonneg k
  have hb : expiryFrequency S m (nvTarget μ h p) = ENNReal.ofReal L :=
    expFreq_eq hμ S m hm _ hz0 L (cesaro_geom _ L 1 r hr0 hr1 zero_le_one hLbd)
  have hbL : (expiryFrequency S m (nvTarget μ h p)).toReal = L := by
    rw [hb, ENNReal.toReal_ofReal hL0]
  obtain ⟨W, hW, hCz⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S
    (nvTarget μ h p) hz0
  have hWν : Tendsto (fun n : ℕ => (∫ c, packing m n c (fun _ => nvTarget μ h p)
      ∂(Measure.infinitePi fun _ : ℕ => μ)) / n) atTop (nhds W) := by
    refine hW.congr fun n => ?_
    rw [integral_path0 S (fun c => packing m n c (fun _ => nvTarget μ h p))
      (pack_meas hm (fun k (c : ℕ → ℝ) => c k) (fun k => measurable_pi_apply k) _ n)]
  have hsuff : w * L ≤ p - (p + h) * r →
      avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w := by
    intro hrate
    apply le_antisymm
    · rw [hCz]
      exact le_iInf₂ fun S' π =>
        suff hμ hint m hm hh hp hw L r hr hr1 hL0 hLbd hrate W hWν S' π
    · exact iInf₂_le S (⟨fun _ _ => nvTarget μ h p, fun _ => measurable_const⟩ : Policy S)
  refine ⟨⟨fun heq => ?_, fun hrate => hsuff (by rwa [hbL, ← hr] at hrate)⟩, fun hZ => ?_⟩
  · rw [hbL, ← hr]
    by_contra hcon
    push_neg at hcon
    have hW0 : 0 ≤ W := ge_of_tendsto' hW fun n =>
      div_nonneg (integral_nonneg fun ω => pack_nonneg hm _ _ n) (Nat.cast_nonneg n)
    have hg0 : 0 ≤ mismatch μ h p (nvTarget μ h p) := nvCost_nonneg μ hh.le hp.le
    have hpos : 0 < mismatch μ h p (nvTarget μ h p) + w * W := by
      by_contra hle
      push_neg at hle
      have hg : mismatch μ h p (nvTarget μ h p) = 0 := by nlinarith [mul_nonneg hw hW0]
      have hI := g_zero_Iio μ hint hh hp _ hg
      have hr00 : r = 0 := by rw [hr, hI, ENNReal.toReal_zero]
      have hLZ : L ≤ (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < nvTarget μ h p}).toReal :=
        le_of_tendsto' hLlim fun k => ak_le_short S m hm _ k
      have hZ0 : S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < nvTarget μ h p} = 0 :=
        le_antisymm ((short_le hμ S m hm _).trans hI.le) zero_le
      rw [hZ0, ENNReal.toReal_zero] at hLZ
      rw [hr00] at hcon
      nlinarith
    obtain ⟨u, φ, hu, huz, -, hφbd, hgap⟩ := nec_gap hμ hint m hm hh hp hw (nvTarget μ h p) hz
      S L r hr hr1 hLbd hrate0 hcon
    have hlt := nec hμ hint m hm hh hp hw S u φ r hu huz hr hr1 hφbd hgap W hW hpos
    have h1 : optCost μ m h p w ≤ avgCost S m h p w (pertPolicy S (nvTarget μ h p) u).y :=
      iInf₂_le S _
    rw [← heq, hCz] at h1
    exact absurd (lt_of_le_of_lt h1 hlt) (lt_irrefl _)
  · apply hsuff
    have hLZ : L ≤ (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < nvTarget μ h p}).toReal :=
      le_of_tendsto' hLlim fun k => ak_le_short S m hm _ k
    rw [← hr] at hZ
    nlinarith [mul_le_mul_of_nonneg_left hLZ hw]
