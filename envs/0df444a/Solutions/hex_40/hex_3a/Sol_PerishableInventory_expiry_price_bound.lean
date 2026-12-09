-- Prove2me | solution 1 for PerishableInventory.expiry_price_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T03:40:56.093074+00:00
-- url     : https://prove2.me/submissions/eafe0a68-118e-414d-b588-baacecd3a2f7

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_b8.hex_9b.Thm_PerishableInventory_one_level_guarantee
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound
import Theorems.hex_86.hex_b8.Thm_PerishableInventory_demandEnv_nonempty
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

namespace ExpiryPriceAux

/-! ### FIFO bookkeeping -/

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

lemma leftover_le {v : ℕ → ℝ} (dd : ℝ) (k : ℕ) : leftover v dd k ≤ v k := min_le_left _ _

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

lemma postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k :=
  postOrder_nonneg (preInv_nonneg m d y t) _ _

lemma sum_leftover {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) {dd : ℝ} (hdd : 0 ≤ dd) :
    ∀ k, ∑ j ∈ Finset.range (k + 1), leftover v dd j =
      max 0 (∑ j ∈ Finset.range (k + 1), v j - dd) := by
  intro k
  induction k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, leftover]
    exact min_eq_right (max_le (hv 0) (by linarith))
  | succ k ih =>
    have e : ∑ j ∈ Finset.range (k + 1 + 1), v j =
        ∑ j ∈ Finset.range (k + 1), v j + v (k + 1) := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ, ih]
    simp only [leftover]
    rw [e]
    set A := ∑ j ∈ Finset.range (k + 1), v j - dd with hA'
    have hv1 := hv (k + 1)
    have e2 : ∑ j ∈ Finset.range (k + 1), v j + v (k + 1) - dd = A + v (k + 1) := by
      rw [hA']; ring
    rw [e2]
    rcases le_total 0 A with hA | hA
    · rw [max_eq_right hA, max_eq_right (by linarith : (0 : ℝ) ≤ A + v (k + 1)),
        min_eq_left (by linarith)]
    · rw [max_eq_left hA]
      rcases le_total 0 (A + v (k + 1)) with hB | hB
      · rw [max_eq_right hB, min_eq_right (by linarith)]
        ring
      · rw [max_eq_left hB, min_eq_right hv1, add_zero]

lemma postInv_of_ne (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) (hk : k ≠ m - 1) :
    postInv m d y t k = preInv m d y t k := by
  simp only [postInv, postOrder, if_neg hk]

lemma preInv_succ (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) (hk : k + 1 < m) :
    preInv m d y (t + 1) k = leftover (postInv m d y t) (d t) (k + 1) := by
  simp only [preInv, ageStock, if_pos hk, postInv]

lemma sum_postOrder (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (r : ℝ) :
    ∑ j ∈ Finset.range m, postOrder m x r j = max (∑ j ∈ Finset.range m, x j) r := by
  have h1 : ∀ j, postOrder m x r j = x j +
      (if j = m - 1 then max 0 (r - ∑ i ∈ Finset.range m, x i) else 0) := by
    intro j
    by_cases hj : j = m - 1
    · simp only [postOrder, if_pos hj]
    · simp only [postOrder, if_neg hj, add_zero]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' (Finset.range m) (m - 1)]
  rw [if_pos (Finset.mem_range.2 (by omega))]
  set I := ∑ j ∈ Finset.range m, x j
  rcases le_total I r with h | h
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ r - I), max_eq_right h]
    ring
  · rw [max_eq_left (by linarith : r - I ≤ 0), max_eq_left h, add_zero]

lemma preInv_top (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, m - 1 ≤ k → preInv m d y t k = 0 := by
  intro t
  cases t with
  | zero => intro k _; simp [preInv]
  | succ t =>
    intro k hk
    have : ¬ (k + 1 < m) := by omega
    simp only [preInv, ageStock, if_neg this]

lemma total_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s) (hy : ∀ t, y t ≤ s) :
    ∀ t, ∑ j ∈ Finset.range m, preInv m d y t j ≤ s := by
  intro t
  induction t with
  | zero => simp [preInv, hs]
  | succ t ih =>
    set v := postOrder m (preInv m d y t) (y t) with hv
    have hv0 : ∀ k, 0 ≤ v k := postOrder_nonneg (preInv_nonneg m d y t) _
    have hpost : ∑ j ∈ Finset.range m, v j ≤ s := by
      rw [hv, sum_postOrder m hm]
      exact max_le ih (hy t)
    have hvm : v m = 0 := by
      rw [hv]
      simp only [postOrder, if_neg (show m ≠ m - 1 by omega)]
      exact preInv_top m d y t m (by omega)
    have hterm : ∀ j ∈ Finset.range m, preInv m d y (t + 1) j ≤ v (j + 1) := by
      intro j _
      by_cases hj : j + 1 < m
      · simp only [preInv, ageStock, if_pos hj]
        exact leftover_le _ _
      · simp only [preInv, ageStock, if_neg hj]
        exact hv0 _
    have h1 := Finset.sum_range_succ' v m
    have h2 := Finset.sum_range_succ v m
    rw [hvm, add_zero] at h2
    calc ∑ j ∈ Finset.range m, preInv m d y (t + 1) j ≤ ∑ j ∈ Finset.range m, v (j + 1) :=
          Finset.sum_le_sum hterm
      _ ≤ s := by linarith [hv0 0]

lemma stock_const (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s) (t : ℕ) :
    stockAfterOrder m d (fun _ => s) t = s := by
  simp only [stockAfterOrder, postInv]
  rw [sum_postOrder m hm]
  exact max_eq_right (total_le m hm d (fun _ => s) s hs (fun _ => le_refl s) t)

/-! ### Every expiring unit was held for its whole life -/

/-- Units with remaining life k left after demand in period t. -/
noncomputable def lo (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : ℝ := leftover (postInv m d y t) (d t) k

lemma lo_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ lo m d y t k :=
  leftover_nonneg (postInv_nonneg m d y t) _ _

lemma lo_step (m : ℕ) (d y : ℕ → ℝ) (t j : ℕ) (hj : j + 1 < m) :
    lo m d y (t + 1) j ≤ lo m d y t (j + 1) := by
  unfold lo
  calc leftover (postInv m d y (t + 1)) (d (t + 1)) j ≤ postInv m d y (t + 1) j :=
        leftover_le _ _
    _ = preInv m d y (t + 1) j := postInv_of_ne m d y (t + 1) j (by omega)
    _ = leftover (postInv m d y t) (d t) (j + 1) := preInv_succ m d y t j hj

lemma lo_chain (m : ℕ) (d y : ℕ → ℝ) :
    ∀ j, j < m → ∀ t, j ≤ t → lo m d y t 0 ≤ lo m d y (t - j) j := by
  intro j
  induction j with
  | zero => intro _ t _; simp
  | succ j ih =>
    intro hj t ht
    have h1 := ih (by omega) t (by omega)
    have h2 := lo_step m d y (t - (j + 1)) j hj
    rw [show t - (j + 1) + 1 = t - j by omega] at h2
    linarith

lemma lo_early (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) (ht : t + 1 < m) : lo m d y t 0 ≤ 0 := by
  have h1 := lo_chain m d y t (by omega) t le_rfl
  rw [Nat.sub_self] at h1
  have h2 : lo m d y 0 t ≤ 0 := by
    unfold lo
    calc leftover (postInv m d y 0) (d 0) t ≤ postInv m d y 0 t := leftover_le _ _
      _ = preInv m d y 0 t := postInv_of_ne m d y 0 t (by omega)
      _ = 0 := rfl
  linarith

/-- Each expiring unit was left over after demand in each of its m periods, so the leftover
stock summed over the horizon is at least m times total expiry. -/
lemma holding_covers_expiry (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (n : ℕ) :
    (m : ℝ) * ∑ t ∈ Finset.range n, expiry m d y t ≤
      ∑ t ∈ Finset.range n, max 0 (stockAfterOrder m d y t - d t) := by
  have hterm : ∀ t, (m : ℝ) * expiry m d y t ≤
      ∑ j ∈ Finset.range m, (if j ≤ t then lo m d y (t - j) j else 0) := by
    intro t
    have he : expiry m d y t = lo m d y t 0 := rfl
    have hnn : 0 ≤ ∑ j ∈ Finset.range m, (if j ≤ t then lo m d y (t - j) j else 0) := by
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact lo_nonneg m d y _ _
      · exact le_refl 0
    rcases Nat.lt_or_ge (t + 1) m with ht | ht
    · have h0 := lo_early m d y t ht
      rw [he]
      nlinarith [lo_nonneg m d y t 0]
    · have hle : ∀ j ∈ Finset.range m,
          lo m d y t 0 ≤ (if j ≤ t then lo m d y (t - j) j else 0) := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        rw [if_pos (show j ≤ t by omega)]
        exact lo_chain m d y j hj' t (by omega)
      calc (m : ℝ) * expiry m d y t = ∑ j ∈ Finset.range m, lo m d y t 0 := by
            rw [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hle
  have hcol : ∀ j, ∑ t ∈ Finset.range n, (if j ≤ t then lo m d y (t - j) j else 0) ≤
      ∑ τ ∈ Finset.range n, lo m d y τ j := by
    intro j
    rcases le_total j n with hjn | hjn
    · rw [← Finset.sum_range_add_sum_Ico _ hjn]
      have h1 : ∑ t ∈ Finset.range j, (if j ≤ t then lo m d y (t - j) j else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [if_neg (show ¬ j ≤ t by have := Finset.mem_range.1 ht; omega)]
      rw [h1, zero_add, Finset.sum_Ico_eq_sum_range]
      have h2 : ∀ k ∈ Finset.range (n - j),
          (if j ≤ j + k then lo m d y (j + k - j) j else 0) = lo m d y k j := fun k _ => by
        rw [if_pos (show j ≤ j + k by omega), Nat.add_sub_cancel_left]
      rw [Finset.sum_congr rfl h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun τ _ _ => lo_nonneg m d y τ j
    · have h1 : ∑ t ∈ Finset.range n, (if j ≤ t then lo m d y (t - j) j else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [if_neg (show ¬ j ≤ t by have := Finset.mem_range.1 ht; omega)]
      rw [h1]
      exact Finset.sum_nonneg fun τ _ => lo_nonneg m d y τ j
  have hleft : ∀ t, ∑ j ∈ Finset.range m, lo m d y t j =
      max 0 (stockAfterOrder m d y t - d t) := by
    intro t
    have := sum_leftover (postInv_nonneg m d y t) (hd t) (m - 1)
    rw [show m - 1 + 1 = m by omega] at this
    exact this
  calc (m : ℝ) * ∑ t ∈ Finset.range n, expiry m d y t
      = ∑ t ∈ Finset.range n, (m : ℝ) * expiry m d y t := Finset.mul_sum _ _ _
    _ ≤ ∑ t ∈ Finset.range n, ∑ j ∈ Finset.range m,
          (if j ≤ t then lo m d y (t - j) j else 0) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range n,
          (if j ≤ t then lo m d y (t - j) j else 0) := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range m, ∑ τ ∈ Finset.range n, lo m d y τ j :=
        Finset.sum_le_sum fun j _ => hcol j
    _ = ∑ τ ∈ Finset.range n, ∑ j ∈ Finset.range m, lo m d y τ j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun t _ => hleft t

/-! ### Packing values -/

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

lemma pack_nonneg {m : ℕ} (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    0 ≤ packing m n d (fun _ => s) := by
  have := le_packing hm d (fun _ => s) (empty_mem m n)
  simpa using this

lemma pack_meas {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] (D : ℕ → Ω → ℝ)
    (hD : ∀ k, Measurable (D k)) (s : ℝ) :
    ∀ n, Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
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

/-! ### The newsvendor target -/

lemma nvTarget_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] {h p : ℝ} (hh : 0 < h)
    (hp : 0 < p) : 0 ≤ nvTarget μ h p := by
  set q := p / (p + h) with hq
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set A : Set ℝ := {y : ℝ | 0 ≤ y ∧ q ≤ (μ (Set.Iic y)).toReal} with hA
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hAne : A.Nonempty := by
    have h1 : ∀ᶠ y in atTop, q < cdf μ y := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hq1)
    obtain ⟨y, hy1, hy2⟩ := (h1.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨y, hy2, by rw [hcdf]; exact hy1.le⟩
  exact le_csInf hAne (fun y hy => hy.1)

lemma demand_meas {μ : Measure ℝ} (S : DemandEnv μ) (k : ℕ) : Measurable (S.D k) :=
  (S.meas k).mono (S.𝓕.le (k + 1)) le_rfl

lemma demand_ae_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  have e : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω
    simp
  rw [e, ← Measure.map_apply (demand_meas S t) measurableSet_Iio, S.law t, hμ]

/-- Under the newsvendor target, mean expiry over n periods is at most n B / (m h). -/
lemma pack_mean_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) {h p : ℝ} (hh : 0 < h) (hp : 0 < p)
    (S : DemandEnv μ) (n : ℕ) :
    (m : ℝ) * h * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => nvTarget μ h p) ∂S.P ≤
      n * nvCost μ h p := by
  set z := nvTarget μ h p with hz
  have hz0 : 0 ≤ z := nvTarget_nonneg μ hh hp
  have hDm := demand_meas S
  have hpos : ∀ x : ℝ, 0 ≤ max 0 (z - x) := fun x => le_max_left _ _
  have hint1 : Integrable (fun x : ℝ => max 0 (z - x)) μ := by
    have hm' : Measurable (fun x : ℝ => max 0 (z - x)) := by fun_prop
    have hg : Integrable (fun x : ℝ => |z| + |x|) μ := (integrable_const |z|).add hint.abs
    refine Integrable.mono' hg hm'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos x)]
    exact max_le (by positivity) (by linarith [le_abs_self z, neg_le_abs x])
  have hintD : ∀ t, Integrable (fun ω => max 0 (z - S.D t ω)) S.P := by
    intro t
    have h1 : Integrable (fun x : ℝ => max 0 (z - x)) (S.P.map (S.D t)) := by
      rw [S.law t]; exact hint1
    exact h1.comp_measurable (hDm t)
  have hEz : ∀ t, ∫ ω, max 0 (z - S.D t ω) ∂S.P = ∫ x, max 0 (z - x) ∂μ := by
    intro t
    have hmeas : AEStronglyMeasurable (fun x : ℝ => max 0 (z - x)) (S.P.map (S.D t)) :=
      (by fun_prop : Measurable (fun x : ℝ => max 0 (z - x))).aestronglyMeasurable
    rw [← integral_map (hDm t).aemeasurable hmeas, S.law t]
  -- h E(z - D)⁺ ≤ g(z)
  have hgz : h * ∫ x, max 0 (z - x) ∂μ ≤ nvCost μ h p := by
    show h * ∫ x, max 0 (z - x) ∂μ ≤ ∫ x, (h * max 0 (z - x) + p * max 0 (x - z)) ∂μ
    rw [← integral_const_mul]
    refine integral_mono (hint1.const_mul h) ?_ fun x => ?_
    · have hm' : Measurable (fun x : ℝ => h * max 0 (z - x) + p * max 0 (x - z)) := by fun_prop
      have hg2 : Integrable (fun x : ℝ => (h + p) * (|z| + |x|)) μ :=
        ((integrable_const |z|).add hint.abs).const_mul (h + p)
      refine Integrable.mono' hg2 hm'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      have h1 : max 0 (z - x) ≤ |z| + |x| :=
        max_le (by positivity) (by linarith [le_abs_self z, neg_le_abs x])
      have h2 : max 0 (x - z) ≤ |z| + |x| :=
        max_le (by positivity) (by linarith [le_abs_self x, neg_le_abs z])
      have hnn : 0 ≤ h * max 0 (z - x) + p * max 0 (x - z) :=
        add_nonneg (mul_nonneg hh.le (le_max_left _ _)) (mul_nonneg hp.le (le_max_left _ _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      nlinarith [mul_le_mul_of_nonneg_left h1 hh.le, mul_le_mul_of_nonneg_left h2 hp.le]
    · simp only
      nlinarith [mul_nonneg hp.le (le_max_left (0 : ℝ) (x - z))]
  -- pathwise bound
  have hpath : ∀ᵐ ω ∂S.P, (m : ℝ) * packing m n (fun k => S.D k ω) (fun _ => z) ≤
      ∑ t ∈ Finset.range n, max 0 (z - S.D t ω) := by
    filter_upwards [demand_ae_nonneg hμ S] with ω hω
    have h1 := fifo_expiry_eq_packing m hm (fun k => S.D k ω) (fun _ => z) hω (fun _ => hz0) n
    have h2 := holding_covers_expiry m hm (fun k => S.D k ω) (fun _ => z) hω n
    simp only [stock_const m hm (fun k => S.D k ω) z hz0] at h2
    rw [← h1]
    exact h2
  have hInt : Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => z)) S.P := by
    refine Integrable.mono' (integrable_finsetSum (Finset.range n) fun t _ => hintD t)
      (pack_meas hm S.D hDm z n).aestronglyMeasurable ?_
    filter_upwards [hpath] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (pack_nonneg hm _ z n)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h0 := pack_nonneg hm (fun k => S.D k ω) z n
    nlinarith
  have hmono := integral_mono_ae (hInt.const_mul (m : ℝ)) (integrable_finsetSum (Finset.range n) fun t _ => hintD t)
    hpath
  rw [integral_const_mul, integral_finsetSum (Finset.range n) fun t _ => hintD t] at hmono
  simp only [hEz, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmono
  have hh0 := hh.le
  calc (m : ℝ) * h * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P
      = h * ((m : ℝ) * ∫ ω, packing m n (fun k => S.D k ω) (fun _ => z) ∂S.P) := by ring
    _ ≤ h * (n * ∫ x, max 0 (z - x) ∂μ) := mul_le_mul_of_nonneg_left hmono hh0
    _ = n * (h * ∫ x, max 0 (z - x) ∂μ) := by ring
    _ ≤ n * nvCost μ h p := mul_le_mul_of_nonneg_left hgz (Nat.cast_nonneg n)

end ExpiryPriceAux

open ExpiryPriceAux in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) :
    menuCost μ m h p w 1 ≤
      ENNReal.ofReal (Real.exp 1 * (m * h + w) / (Real.exp 1 * m * h + (Real.exp 1 - 1) * w)) *
        optCost μ m h p w := by
  obtain ⟨S⟩ := demandEnv_nonempty μ
  set z := nvTarget μ h p with hz
  set B := nvCost μ h p with hBdef
  have hz0 : 0 ≤ z := nvTarget_nonneg μ hh hp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < (m : ℝ) * h := mul_pos (by linarith) hh
  have hB0 : 0 ≤ B := by
    show 0 ≤ ∫ x, (h * max 0 (z - x) + p * max 0 (x - z)) ∂μ
    exact integral_nonneg fun x =>
      add_nonneg (mul_nonneg hh.le (le_max_left _ _)) (mul_nonneg hp.le (le_max_left _ _))
  obtain ⟨W, hW, hC⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S z hz0
  -- mean expiry at the newsvendor target is at most B / (m h)
  have hWle : W ≤ B / (m * h) := by
    refine le_of_tendsto' hW fun n => ?_
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero, div_zero]
      exact div_nonneg hB0 hA.le
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 := pack_mean_le μ hμ hint m hm hh hp S n
      rw [div_le_div_iff₀ hn' hA]
      linarith
  -- the newsvendor target is a single admissible level
  have hC1 : menuCost μ m h p w 1 ≤ ENNReal.ofReal (B + w * (B / (m * h))) := by
    let π : Policy S := ⟨fun _ _ => z, fun _ => measurable_const⟩
    have hle : menuCost μ m h p w 1 ≤ avgCost S m h p w π.y := by
      unfold menuCost
      refine iInf_le_of_le S (iInf_le_of_le {z} (iInf_le_of_le (by simp) (iInf_le_of_le π
        (iInf_le_of_le (fun t ω => by simp [π]) le_rfl))))
    refine hle.trans ?_
    show avgCost S m h p w (fun _ _ => z) ≤ _
    rw [hC]
    exact ENNReal.ofReal_le_ofReal (by
      have : w * W ≤ w * (B / (m * h)) := mul_le_mul_of_nonneg_left hWle hw
      show mismatch μ h p z + w * W ≤ B + w * (B / (m * h))
      have hmz : mismatch μ h p z = B := rfl
      linarith)
  have h1 := one_level_guarantee μ hμ hint m hm h p w hh hp hw
  have hBO := newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw
  set C := menuCost μ m h p w 1 with hCdef
  set O := optCost μ m h p w with hOdef
  set e := Real.exp 1 with he
  have he1 : 1 < e := by rw [he]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have he0 : 0 < e := by linarith
  set k := e * (m * h + w) / (e * m * h + (e - 1) * w) with hk
  have hD : 0 < e * m * h + (e - 1) * w := by
    have h2 : 0 < e * m * h := by rw [mul_assoc]; exact mul_pos he0 hA
    have h3 : 0 ≤ (e - 1) * w := mul_nonneg (by linarith) hw
    linarith
  have hk0 : 0 < k := div_pos (mul_pos he0 (by linarith)) hD
  rcases eq_or_ne O ⊤ with hOt | hOt
  · rw [hOt, ENNReal.mul_top (by simp [hk0])]
    exact le_top
  -- real forms
  have hCt : C ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC1
  set Cr := C.toReal with hCr
  set Or := O.toReal with hOr
  have hCeq : C = ENNReal.ofReal Cr := (ENNReal.ofReal_toReal hCt).symm
  have hOeq : O = ENNReal.ofReal Or := (ENNReal.ofReal_toReal hOt).symm
  have hCr0 : 0 ≤ Cr := ENNReal.toReal_nonneg
  have hOr0 : 0 ≤ Or := ENNReal.toReal_nonneg
  have hBOr : B ≤ Or := by
    rw [hOeq] at hBO
    exact (ENNReal.ofReal_le_ofReal_iff hOr0).1 hBO
  have hCB : Cr ≤ B + w * (B / (m * h)) := by
    rw [hCeq] at hC1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hC1
  have hthm : (1 - e⁻¹) * (Cr - B) ≤ Or - B := by
    rw [hCeq, hOeq, ← ENNReal.ofReal_sub _ hB0, ← ENNReal.ofReal_sub _ hB0,
      ← ENNReal.ofReal_mul (by rw [Real.exp_neg]; exact sub_nonneg.2 (inv_le_one_of_one_le₀ he1.le))]
      at h1
    rw [Real.exp_neg, ← he] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h1
  have hkey : Cr ≤ k * Or := by
    rw [hk, div_mul_eq_mul_div, le_div_iff₀ hD]
    have hinv : e * e⁻¹ = 1 := mul_inv_cancel₀ he0.ne'
    have h3 : (e - 1) * (Cr - B) ≤ e * (Or - B) := by
      have := mul_le_mul_of_nonneg_left hthm he0.le
      have hfac : e * (1 - e⁻¹) = e - 1 := by rw [mul_sub, mul_one, hinv]
      calc (e - 1) * (Cr - B) = e * (1 - e⁻¹) * (Cr - B) := by rw [hfac]
        _ = e * ((1 - e⁻¹) * (Cr - B)) := by ring
        _ ≤ e * (Or - B) := this
    have h4 : Cr * (m * h) ≤ B * (m * h) + w * B := by
      have := mul_le_mul_of_nonneg_right hCB hA.le
      have e5 : (B + w * (B / (m * h))) * (m * h) = B * (m * h) + w * B := by
        field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ m * h + w)]
  rw [hCeq, hOeq, ← ENNReal.ofReal_mul hk0.le]
  exact ENNReal.ofReal_le_ofReal hkey
