-- Prove2me | solution 1 for ScreeningFrontiers.thm4_necessity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:02:50.984838+00:00
-- url     : https://prove2.me/submissions/cc7bac76-52a4-4c1b-a7da-5c05d8bb6951

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery
import Theorems.hex_ee.hex_a8.Thm_ScreeningFrontiers_oie_facts
import Theorems.hex_46.hex_da.Thm_ScreeningFrontiers_adj_lotteries_total

open MeasureTheory Set ScreeningFrontiers

noncomputable def t4n_prior (tL tH π : ℝ) : Measure ℝ :=
  ENNReal.ofReal π • Measure.dirac tH + ENNReal.ofReal (1 - π) • Measure.dirac tL

lemma t4n_prior_int (tL tH π : ℝ) (f : ℝ → ℝ) :
    Integrable f (t4n_prior tL tH π) := by
  unfold t4n_prior
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma t4n_prior_integral (tL tH π : ℝ) (hπ : π ∈ Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    ∫ t, f t ∂(t4n_prior tL tH π) = π * f tH + (1 - π) * f tL := by
  unfold t4n_prior
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]
  rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  rw [ENNReal.toReal_ofReal hπ.1, ENNReal.toReal_ofReal (by linarith [hπ.2])]
  simp [smul_eq_mul]

lemma t4n_prior_type (tl th tL tH π : ℝ) (hπ : π ∈ Icc (0:ℝ) 1) (hL : tL ∈ Icc tl th)
    (hH : tH ∈ Icc tl th) : IsTypeDistribution (Icc tl th) (t4n_prior tL tH π) := by
  refine ⟨⟨?_⟩, ?_⟩
  · unfold t4n_prior
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hπ.1 (by linarith [hπ.2])]
    simp
  · unfold t4n_prior
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_Icc.compl), Measure.dirac_apply' _ (measurableSet_Icc.compl)]
    simp [hL, hH]

lemma t4n_ext_le (f g : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h : ∀ s ∈ Ioo a b, f s ≤ g s) :
    ∀ s ∈ Icc a b, f s ≤ g s := by
  intro s hs
  rw [← closure_Ioo hab.ne] at hs hf hg
  exact le_on_closure h hf hg hs

section menu
variable {X : Type*}

noncomputable def t4n_clamp (tl th t : ℝ) : ℝ := max tl (min t th)

lemma t4n_clamp_mem (tl th t : ℝ) (h : tl ≤ th) : t4n_clamp tl th t ∈ Icc tl th :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

lemma t4n_clamp_eq (tl th t : ℝ) (ht : t ∈ Icc tl th) : t4n_clamp tl th t = t := by
  unfold t4n_clamp; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma t4n_cont_clamp (tl th : ℝ) (h : tl ≤ th) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc tl th)) :
    Continuous (fun t => f (t4n_clamp tl th t)) := by
  refine hf.comp_continuous ?_ (fun t => t4n_clamp_mem tl th t h)
  unfold t4n_clamp; fun_prop

noncomputable def t4n_menu (tl th : ℝ) (o : X) (v : X → ℝ → ℝ) (c1 c2 : X) (p1 p2 : ℝ) : Mech X where
  alloc t := if v c2 (t4n_clamp tl th t) - p2 ≤ v c1 (t4n_clamp tl th t) - p1 ∧
      0 ≤ v c1 (t4n_clamp tl th t) - p1 then c1
    else if 0 ≤ v c2 (t4n_clamp tl th t) - p2 then c2 else o
  pay t := if v c2 (t4n_clamp tl th t) - p2 ≤ v c1 (t4n_clamp tl th t) - p1 ∧
      0 ≤ v c1 (t4n_clamp tl th t) - p1 then p1
    else if 0 ≤ v c2 (t4n_clamp tl th t) - p2 then p2 else 0

lemma t4n_menu_feasible [MeasurableSpace X] (tl th : ℝ) (o : X) (v : X → ℝ → ℝ) (hle : tl ≤ th) (hvo : ∀ t, v o t = 0)
    (hc : ∀ z, ContinuousOn (v z) (Icc tl th)) (c1 c2 : X) (p1 p2 : ℝ) (μ : Measure ℝ)
    (hint : ∀ f : ℝ → ℝ, Integrable f μ) :
    Feasible v (Icc tl th) univ μ (t4n_menu tl th o v c1 c2 p1 p2) := by
  have h1 := t4n_cont_clamp tl th hle _ (hc c1)
  have h2 := t4n_cont_clamp tl th hle _ (hc c2)
  have hs1 : MeasurableSet {t | v c2 (t4n_clamp tl th t) - p2 ≤ v c1 (t4n_clamp tl th t) - p1 ∧
      0 ≤ v c1 (t4n_clamp tl th t) - p1} := by
    exact ((isClosed_le (h2.sub continuous_const) (h1.sub continuous_const)).inter
      (isClosed_le continuous_const (h1.sub continuous_const))).measurableSet
  have hs2 : MeasurableSet {t | 0 ≤ v c2 (t4n_clamp tl th t) - p2} :=
    (isClosed_le continuous_const (h2.sub continuous_const)).measurableSet
  have key : ∀ t ∈ Icc tl th,
      v c1 t - p1 ≤ v ((t4n_menu tl th o v c1 c2 p1 p2).alloc t) t -
        (t4n_menu tl th o v c1 c2 p1 p2).pay t ∧
      v c2 t - p2 ≤ v ((t4n_menu tl th o v c1 c2 p1 p2).alloc t) t -
        (t4n_menu tl th o v c1 c2 p1 p2).pay t ∧
      0 ≤ v ((t4n_menu tl th o v c1 c2 p1 p2).alloc t) t -
        (t4n_menu tl th o v c1 c2 p1 p2).pay t := by
    intro t ht
    simp only [t4n_menu, t4n_clamp_eq tl th t ht]
    by_cases hA : v c2 t - p2 ≤ v c1 t - p1 ∧ 0 ≤ v c1 t - p1
    · rw [if_pos hA, if_pos hA]; exact ⟨le_rfl, hA.1, hA.2⟩
    · rw [if_neg hA, if_neg hA]
      by_cases hB : 0 ≤ v c2 t - p2
      · rw [if_pos hB, if_pos hB]
        have : v c1 t - p1 < v c2 t - p2 := by
          by_contra hc'; push Not at hc'; exact hA ⟨hc', le_trans hB hc'⟩
        exact ⟨this.le, le_rfl, hB⟩
      · rw [if_neg hB, if_neg hB, hvo]
        have : v c1 t - p1 ≤ 0 := by
          by_contra hc'; push Not at hc'
          by_cases hh : v c2 t - p2 ≤ v c1 t - p1
          · exact hA ⟨hh, hc'.le⟩
          · push Not at hh; exact hB (by linarith)
        refine ⟨by linarith, by linarith, by linarith⟩
  refine ⟨⟨?_, ?_, hint _, hint _⟩, fun _ _ => mem_univ _, ?_, ?_⟩
  · exact Measurable.ite hs1 measurable_const (Measurable.ite hs2 measurable_const measurable_const)
  · exact Measurable.ite hs1 measurable_const (Measurable.ite hs2 measurable_const measurable_const)
  · intro t ht s _
    obtain ⟨k1, k2, k3⟩ := key t ht
    simp only [t4n_menu] at k1 k2 k3 ⊢
    by_cases hA : v c2 (t4n_clamp tl th s) - p2 ≤ v c1 (t4n_clamp tl th s) - p1 ∧
        0 ≤ v c1 (t4n_clamp tl th s) - p1
    · rw [if_pos hA, if_pos hA]; exact k1
    · rw [if_neg hA, if_neg hA]
      by_cases hB : 0 ≤ v c2 (t4n_clamp tl th s) - p2
      · rw [if_pos hB, if_pos hB]; exact k2
      · rw [if_neg hB, if_neg hB, hvo]; linarith
  · intro t ht
    exact (key t ht).2.2

lemma t4n_menu_pay_ge (tl th : ℝ) (o : X) (v : X → ℝ → ℝ) (c1 c2 : X) (p1 p2 : ℝ) (t : ℝ)
    (ht : t ∈ Icc tl th) (hp : p2 ≤ p1) (h2 : 0 ≤ v c2 t - p2) :
    p2 ≤ (t4n_menu tl th o v c1 c2 p1 p2).pay t := by
  simp only [t4n_menu, t4n_clamp_eq tl th t ht]
  split_ifs <;> linarith

lemma t4n_menu_pay_eq (tl th : ℝ) (o : X) (v : X → ℝ → ℝ) (c1 c2 : X) (p1 p2 : ℝ) (t : ℝ)
    (ht : t ∈ Icc tl th) (h1 : v c2 t - p2 ≤ v c1 t - p1) (h0 : 0 ≤ v c1 t - p1) :
    (t4n_menu tl th o v c1 c2 p1 p2).pay t = p1 := by
  simp only [t4n_menu, t4n_clamp_eq tl th t ht]
  rw [if_pos ⟨h1, h0⟩]

end menu

section pair
variable {X : Type*} [MeasurableSpace X]

lemma t4n_pair_integral [MeasurableSingletonClass X] (y y' : X) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) (f : X → ℝ) :
    ∫ x, f x ∂(pairLottery y y' α) = (1 - α) * f y + α * f y' := by
  unfold pairLottery
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]
  rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  rw [ENNReal.toReal_ofReal hα.1, ENNReal.toReal_ofReal (by linarith [hα.2])]
  simp [smul_eq_mul]

lemma t4n_pair_prob (y y' : X) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (pairLottery y y' α) := by
  constructor
  unfold pairLottery
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hα.2]) hα.1]
  simp

end pair

section W
variable {X : Type*}

def t4n_D (v : X → ℝ → ℝ) (y : ℕ → X) (k : ℕ) (t : ℝ) : ℝ := v (y (k + 1)) t - v (y k) t

noncomputable def t4n_cl (z : ℝ) : ℝ := max 0 (min z 1)

noncomputable def t4n_W (v : X → ℝ → ℝ) (y : ℕ → X) (m : ℕ) (r t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, t4n_cl (r - k) * t4n_D v y k t

lemma t4n_cl_mono {a b : ℝ} (h : a ≤ b) : t4n_cl a ≤ t4n_cl b := by
  unfold t4n_cl; exact max_le_max le_rfl (min_le_min h le_rfl)

lemma t4n_W_cont_r (v : X → ℝ → ℝ) (y : ℕ → X) (m : ℕ) (t : ℝ) :
    Continuous (fun r => t4n_W v y m r t) := by
  unfold t4n_W t4n_cl
  fun_prop

lemma t4n_W_cont_t (v : X → ℝ → ℝ) (y : ℕ → X) (m : ℕ) (r : ℝ) (s : Set ℝ)
    (hc : ∀ z, ContinuousOn (v z) s) : ContinuousOn (fun t => t4n_W v y m r t) s := by
  unfold t4n_W t4n_D
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  exact continuousOn_const.mul ((hc _).sub (hc _))

lemma t4n_W_zero (v : X → ℝ → ℝ) (y : ℕ → X) (m : ℕ) (t : ℝ) : t4n_W v y m 0 t = 0 := by
  unfold t4n_W
  refine Finset.sum_eq_zero (fun k _ => ?_)
  have : t4n_cl (0 - (k : ℝ)) = 0 := by
    unfold t4n_cl
    have : (0:ℝ) - k ≤ 0 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    rw [min_eq_left (by linarith), max_eq_left this]
  rw [this, zero_mul]

lemma t4n_W_top (v : X → ℝ → ℝ) (y : ℕ → X) (m : ℕ) (t : ℝ) :
    t4n_W v y m m t = v (y m) t - v (y 0) t := by
  unfold t4n_W
  have : ∀ k ∈ Finset.range m, t4n_cl ((m : ℝ) - k) * t4n_D v y k t = t4n_D v y k t := by
    intro k hk
    have hk' : k + 1 ≤ m := Finset.mem_range.mp hk
    have : (1 : ℝ) ≤ (m : ℝ) - k := by
      have : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk'
      push_cast at this; linarith
    unfold t4n_cl; rw [min_eq_right this, max_eq_right zero_le_one, one_mul]
  rw [Finset.sum_congr rfl this]
  unfold t4n_D
  exact Finset.sum_range_sub (fun k => v (y k) t) m

lemma t4n_W_form (v : X → ℝ → ℝ) (y : ℕ → X) (m k : ℕ) (hk : k < m) (r t : ℝ)
    (hr : r ∈ Icc (k : ℝ) (k + 1)) :
    t4n_W v y m r t = v (y k) t - v (y 0) t + (r - k) * t4n_D v y k t := by
  unfold t4n_W
  have hsplit : Finset.range m = Finset.range k ∪ Finset.Ico k m := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hk.le]
  rw [hsplit, Finset.sum_union (by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 k m)]
  have h1 : ∑ j ∈ Finset.range k, t4n_cl (r - j) * t4n_D v y j t = v (y k) t - v (y 0) t := by
    have : ∀ j ∈ Finset.range k, t4n_cl (r - j) * t4n_D v y j t = t4n_D v y j t := by
      intro j hj
      have hj' : j + 1 ≤ k := Finset.mem_range.mp hj
      have : (1 : ℝ) ≤ r - j := by
        have : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hj'
        push_cast at this; linarith [hr.1]
      unfold t4n_cl; rw [min_eq_right this, max_eq_right zero_le_one, one_mul]
    rw [Finset.sum_congr rfl this]
    unfold t4n_D
    exact Finset.sum_range_sub (fun j => v (y j) t) k
  have h2 : ∑ j ∈ Finset.Ico k m, t4n_cl (r - j) * t4n_D v y j t = (r - k) * t4n_D v y k t := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩)]
    · unfold t4n_cl
      rw [min_eq_left (by linarith [hr.2]), max_eq_right (by linarith [hr.1])]
    · intro j hj hjk
      have hj1 : k + 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      have : r - j ≤ 0 := by
        have : ((k + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj1
        push_cast at this; linarith [hr.2]
      unfold t4n_cl; rw [min_eq_left (by linarith), max_eq_left this, zero_mul]
  rw [h1, h2]

lemma t4n_W_mono (v : X → ℝ → ℝ) (y : ℕ → X) (m : ℕ) (t : ℝ)
    (hD : ∀ k < m, 0 ≤ t4n_D v y k t) {r r' : ℝ} (h : r ≤ r') :
    t4n_W v y m r t ≤ t4n_W v y m r' t := by
  unfold t4n_W
  refine Finset.sum_le_sum (fun k hk => ?_)
  exact mul_le_mul_of_nonneg_right (t4n_cl_mono (by linarith)) (hD k (Finset.mem_range.mp hk))

lemma t4n_W_strict (v : X → ℝ → ℝ) (y : ℕ → X) (m : ℕ) (t : ℝ)
    (hD : ∀ k < m, 0 < t4n_D v y k t) {r r' : ℝ} (h : r < r') (h0 : 0 ≤ r) (hm : r < m) :
    t4n_W v y m r t < t4n_W v y m r' t := by
  unfold t4n_W
  have hk0 : ⌊r⌋₊ < m := by
    have := Nat.floor_lt h0 |>.mpr hm
    exact this
  refine Finset.sum_lt_sum (fun k hk => ?_) ⟨⌊r⌋₊, Finset.mem_range.mpr hk0, ?_⟩
  · exact mul_le_mul_of_nonneg_right (t4n_cl_mono (by linarith))
      (hD k (Finset.mem_range.mp hk)).le
  · refine mul_lt_mul_of_pos_right ?_ (hD _ hk0)
    have hf1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le h0
    have hf2 : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
    unfold t4n_cl
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))

lemma t4n_exists_k (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : r ∈ Icc (0:ℝ) m) :
    ∃ k : ℕ, k < m ∧ r ∈ Icc (k : ℝ) (k + 1) := by
  by_cases h : r < m
  · refine ⟨⌊r⌋₊, ?_, Nat.floor_le hr.1, (Nat.lt_floor_add_one r).le⟩
    exact Nat.floor_lt hr.1 |>.mpr h
  · have hrm : r = m := le_antisymm hr.2 (not_lt.mp h)
    refine ⟨m - 1, by omega, ?_, ?_⟩
    · rw [hrm]; have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      exact this
    · rw [hrm, Nat.cast_sub hm]; simp

end W

lemma t4n_ratio_mono (tl th : ℝ) (f g f' g' : ℝ → ℝ)
    (hf : ∀ t ∈ Ioo tl th, HasDerivAt f (f' t) t) (hg : ∀ t ∈ Ioo tl th, HasDerivAt g (g' t) t)
    (hfpos : ∀ t ∈ Ioo tl th, 0 < f t) (hgpos : ∀ t ∈ Ioo tl th, 0 < g t)
    (hlt : ∀ t ∈ Ioo tl th, f' t / f t < g' t / g t) :
    MonotoneOn (fun t => g t / f t) (Ioo tl th) := by
  have hd : ∀ t ∈ Ioo tl th, HasDerivAt (fun t => g t / f t)
      ((g' t * f t - g t * f' t) / f t ^ 2) t :=
    fun t ht => (hg t ht).div (hf t ht) (hfpos t ht).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ioo tl th) ?_ ?_ ?_
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioo]; exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro t ht
    rw [(hd t ht).deriv]
    have h1 := hlt t ht
    have hf0 := hfpos t ht
    have hg0 := hgpos t ht
    rw [div_lt_div_iff₀ hf0 hg0] at h1
    apply div_nonneg _ (sq_nonneg _)
    nlinarith

lemma t4n_enum {X : Type*} (tl th : ℝ) (htt : tl < th) (o : X) (v vt : X → ℝ → ℝ)
    (hvo : ∀ t, v o t = 0) (hv : ∀ x, ∀ t ∈ Icc tl th, 0 ≤ v x t)
    (Y : Set X) (hYfin : Y.Finite) (hoY : o ∈ Y) (hOIE : HasOIE v vt tl th Y) :
    ∃ (m : ℕ) (y : ℕ → X), y 0 = o ∧ (∀ k ≤ m, y k ∈ Y) ∧ (∀ z ∈ Y, ∃ k ≤ m, y k = z) ∧
      (∀ k k', k < k' → k' ≤ m → surplusLT v tl th (y k) (y k')) ∧
      (∀ k, k + 2 ≤ m → ∀ t ∈ Ioo tl th,
        incLogDeriv v vt (y k) (y (k + 1)) t < incLogDeriv v vt (y (k + 1)) (y (k + 2)) t) := by
  obtain ⟨S, ξ, hYS, hlt, -, hlog⟩ := hOIE
  have ht0 : (tl + th) / 2 ∈ Ioo tl th := ⟨by linarith, by linarith⟩
  have hinj : InjOn ξ S := by
    intro s hs s' hs' he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hlt s hs s' hs' h _ ht0; rw [he] at this; exact lt_irrefl _ this
    · have := hlt s' hs' s hs h _ ht0; rw [he] at this; exact lt_irrefl _ this
  have hSfin : S.Finite := Set.Finite.of_finite_image (hYS ▸ hYfin) hinj
  set F := hSfin.toFinset with hF
  set n := F.card with hn
  have hnpos : 0 < n := by
    rw [hYS] at hoY
    obtain ⟨s, hs, -⟩ := hoY
    exact Finset.card_pos.mpr ⟨s, hSfin.mem_toFinset.mpr hs⟩
  set e := F.orderEmbOfFin rfl with he
  let g : ℕ → ℝ := fun k => e ⟨min k (n - 1), by omega⟩
  have hgS : ∀ k, g k ∈ S := fun k => hSfin.mem_toFinset.mp (F.orderEmbOfFin_mem rfl _)
  have hgmono : ∀ k k', k < k' → k' ≤ n - 1 → g k < g k' := by
    intro k k' hkk hk'
    apply e.strictMono
    show min k (n - 1) < min k' (n - 1)
    rw [min_eq_left (by omega), min_eq_left hk']; exact hkk
  refine ⟨n - 1, fun k => ξ (g k), ?_, ?_, ?_, ?_, ?_⟩
  · -- y 0 = o
    rw [hYS] at hoY
    obtain ⟨s, hs, hso⟩ := hoY
    have hsF : s ∈ (F : Set ℝ) := hSfin.mem_toFinset.mpr hs
    rw [← F.range_orderEmbOfFin rfl] at hsF
    obtain ⟨i, hi⟩ := hsF
    have hgi : g i.val = s := by
      rw [← hi]; show e _ = e i; congr 1; ext; simp; omega
    by_cases h0 : i.val = 0
    · show ξ (g 0) = o; rw [← h0, hgi, hso]
    · exfalso
      have := hlt (g 0) (hgS 0) (g i.val) (hgS _) (hgmono 0 i.val (by omega) (by omega)) _ ht0
      rw [hgi, hso, hvo] at this
      have := hv (ξ (g 0)) _ (Ioo_subset_Icc_self ht0)
      linarith
  · intro k _; rw [hYS]; exact ⟨g k, hgS k, rfl⟩
  · intro z hz
    rw [hYS] at hz
    obtain ⟨s, hs, hsz⟩ := hz
    have hsF : s ∈ (F : Set ℝ) := hSfin.mem_toFinset.mpr hs
    rw [← F.range_orderEmbOfFin rfl] at hsF
    obtain ⟨i, hi⟩ := hsF
    refine ⟨i.val, by omega, ?_⟩
    show ξ (g i.val) = z
    have hgi : g i.val = s := by
      rw [← hi]; show e _ = e i; congr 1; ext; simp; omega
    rw [hgi, hsz]
  · intro k k' hkk hk'
    exact hlt _ (hgS k) _ (hgS k') (hgmono k k' hkk hk')
  · intro k hk t ht
    exact hlog _ (hgS k) _ (hgS (k + 1)) _ (hgS (k + 2)) (hgmono _ _ (by omega) (by omega))
      (hgmono _ _ (by omega) (by omega)) t ht

theorem solution {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (hv : ∀ x, ∀ t ∈ Icc tl th, 0 ≤ v x t)
    (Y : Set X) (hYfin : Y.Finite) (hoY : o ∈ Y) (hOIE : HasOIE v vt tl th Y)
    (hopt : ∀ μ : Measure ℝ, IsTypeDistribution (Icc tl th) μ →
      OptimalMenu v (Icc tl th) univ μ (fun _ => 0) Y) :
    IsGeneralizedFrontier v tl th Y := by
  have htt : tl < th := hM.1
  have hvo : ∀ t, v o t = 0 := hM.2.2.1
  have hjc := hM.2.2.2.1
  have hderiv := hM.2.2.2.2.2.1
  have hsm := hM.2.2.2.2.2.2
  have hc : ∀ z, ContinuousOn (v z) (Icc tl th) := fun z =>
    hjc.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨mem_univ _, hs⟩)
  obtain ⟨htot, -, hinc⟩ := oie_facts tl th o v vt hM Y hoY hOIE
  obtain ⟨m, y, hy0, hyY, hYy, hylt, hylog⟩ :=
    t4n_enum tl th htt o v vt hvo hv Y hYfin hoY hOIE
  have ht0 : (tl + th) / 2 ∈ Ioo tl th := ⟨by linarith, by linarith⟩
  have hle : ∀ k k', k ≤ k' → k' ≤ m → surplusLE v tl th (y k) (y k') := by
    intro k k' hkk hk'
    rcases eq_or_lt_of_le hkk with h | h
    · rw [h]; exact htot.1 _ (hyY k' hk')
    · rcases htot.2.2.2 _ (hyY k (by omega)) _ (hyY k' hk') with h' | h'
      · exact h'
      · exfalso
        have h1 := hylt k k' h hk' _ ht0
        have h2 := h' _ (Ioo_subset_Icc_self ht0)
        linarith
  have hne : ∀ k k', k < k' → k' ≤ m → y k ≠ y k' := by
    intro k k' h hk' he
    have h1 := hylt k k' h hk' _ ht0
    rw [he] at h1; exact lt_irrefl _ h1
  have hD0 : ∀ k < m, ∀ t ∈ Icc tl th, 0 ≤ t4n_D v y k t := by
    intro k hk t ht
    have := hle k (k + 1) (by omega) (by omega) t ht
    unfold t4n_D; linarith
  have hDsm : ∀ k < m, StrictMonoOn (t4n_D v y k) (Icc tl th) := by
    intro k hk
    exact hinc _ (hyY k (by omega)) _ (hyY (k + 1) (by omega)) (hle k (k + 1) (by omega) (by omega))
      (hne k (k + 1) (by omega) (by omega))
  have hDpos : ∀ k < m, ∀ t ∈ Icc tl th, tl < t → 0 < t4n_D v y k t := by
    intro k hk t ht htl
    have h1 := hDsm k hk ⟨le_rfl, htt.le⟩ ht htl
    have h2 := hD0 k hk tl ⟨le_rfl, htt.le⟩
    linarith
  have hytop : ∀ z ∈ Y, ∀ t ∈ Icc tl th, v z t ≤ v (y m) t := by
    intro z hz t ht
    obtain ⟨j, hj, rfl⟩ := hYy z hz
    exact hle j m hj le_rfl t ht
  have hvy0 : ∀ t, v (y 0) t = 0 := by rw [hy0]; exact hvo
  have hDd : ∀ k, ∀ t ∈ Ioo tl th, HasDerivAt (t4n_D v y k)
      (vt (y (k + 1)) t - vt (y k) t) t := by
    intro k t ht
    have hn : Icc tl th ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    exact ((hderiv _ t (Ioo_subset_Icc_self ht)).hasDerivAt hn).sub
      ((hderiv _ t (Ioo_subset_Icc_self ht)).hasDerivAt hn)
  have hratio : ∀ k, k + 2 ≤ m →
      MonotoneOn (fun t => t4n_D v y (k + 1) t / t4n_D v y k t) (Ioo tl th) := by
    intro k hk
    refine t4n_ratio_mono tl th _ _ _ _ (hDd k) (hDd (k + 1))
      (fun t ht => hDpos k (by omega) t (Ioo_subset_Icc_self ht) ht.1)
      (fun t ht => hDpos (k + 1) (by omega) t (Ioo_subset_Icc_self ht) ht.1) ?_
    intro t ht
    have := hylog k hk t ht
    unfold incLogDeriv at this
    unfold t4n_D
    exact this
  have hρ : ∀ tL tH, tL ∈ Ioo tl th → tH ∈ Ioo tl th → tL < tH → ∀ l l', l ≤ l' → l' < m →
      t4n_D v y l' tL / t4n_D v y l' tH ≤ t4n_D v y l tL / t4n_D v y l tH := by
    intro tL tH hL hH hLH l l' hll' hl'
    induction l', hll' using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      have h1 := hratio j (by omega) hL hH hLH.le
      simp only at h1
      have p1 := hDpos j (by omega) tL (Ioo_subset_Icc_self hL) hL.1
      have p2 := hDpos j (by omega) tH (Ioo_subset_Icc_self hH) hH.1
      have p3 := hDpos (j + 1) hl' tL (Ioo_subset_Icc_self hL) hL.1
      have p4 := hDpos (j + 1) hl' tH (Ioo_subset_Icc_self hH) hH.1
      rw [div_le_div_iff₀ p1 p2] at h1
      rw [div_le_div_iff₀ p4 p2]
      linarith
  have hopt' : ∀ tL tH π : ℝ, π ∈ Icc (0:ℝ) 1 → tL ∈ Icc tl th → tH ∈ Icc tl th →
      ∀ (c1 c2 : X) (p1 p2 : ℝ), ∃ j ≤ m,
        π * (t4n_menu tl th o v c1 c2 p1 p2).pay tH +
          (1 - π) * (t4n_menu tl th o v c1 c2 p1 p2).pay tL ≤
        π * v (y m) tH + v (y j) tL - π * v (y j) tH := by
    intro tL tH π hπ hL hH c1 c2 p1 p2
    obtain ⟨mY, ⟨-, hrange, hIC, hIR⟩, hmax⟩ := hopt _ (t4n_prior_type tl th tL tH π hπ hL hH)
    have h1 := hmax _ (t4n_menu_feasible tl th o v htt.le hvo hc c1 c2 p1 p2 _
      (t4n_prior_int tL tH π))
    unfold objective at h1
    rw [t4n_prior_integral tL tH π hπ, t4n_prior_integral tL tH π hπ] at h1
    simp only [zero_mul, zero_add] at h1
    have hyL : mY.alloc tL ∈ Y := (hrange tL hL).1
    have hyH : mY.alloc tH ∈ Y := (hrange tH hH).1
    obtain ⟨j, hj, hjy⟩ := hYy _ hyL
    refine ⟨j, hj, ?_⟩
    have hir := hIR tL hL
    have hic := hIC tH hH tL hL
    have htop := hytop _ hyH tH hH
    rw [hjy]
    have : mY.pay tH ≤ v (y m) tH - v (mY.alloc tL) tH + mY.pay tL := by linarith
    have := mul_le_mul_of_nonneg_left this hπ.1
    nlinarith [hπ.1, hπ.2]
  have hcl : ∀ α, t4n_cl α ∈ Icc (0:ℝ) 1 := fun α =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcl_eq : ∀ α ∈ Icc (0:ℝ) 1, t4n_cl α = α := fun α hα => by
    unfold t4n_cl; rw [min_eq_left hα.2, max_eq_right hα.1]
  let Fm : X × X → ℝ → ProbabilityMeasure X := fun p α =>
    ⟨pairLottery p.1 p.2 (t4n_cl α), t4n_pair_prob p.1 p.2 _ (hcl α)⟩
  let Pset : Set (X × X) := {p | AdjIn (surplusLE v tl th) Y p.1 p.2}
  let A : Set (ProbabilityMeasure X) := ⋃ p ∈ Pset, Fm p '' Icc (0:ℝ) 1
  have hAadj : ∀ a ∈ A, (a : Measure X) ∈ adjLotteries (surplusLE v tl th) Y := by
    intro a ha
    simp only [A, mem_iUnion, mem_image] at ha
    obtain ⟨p, hp, α, hα, rfl⟩ := ha
    exact ⟨p.1, p.2, t4n_cl α, hp, hcl α, rfl⟩
  have hadjT := adj_lotteries_total (surplusLE v tl th) Y htot
  have hFval : ∀ p : X × X, ∀ α ∈ Icc (0:ℝ) 1, ∀ s,
      lotteryValue v ((Fm p α : ProbabilityMeasure X) : Measure X) s =
        (1 - α) * v p.1 s + α * v p.2 s := by
    intro p α hα s
    show ∫ z, v z s ∂(pairLottery p.1 p.2 (t4n_cl α)) = _
    rw [t4n_pair_integral _ _ _ (hcl α), hcl_eq α hα]
  have hlot : ∀ r ∈ Icc (0:ℝ) m, ∃ a ∈ A, ∀ s,
      lotteryValue v (a : Measure X) s = t4n_W v y m r s := by
    intro r hr
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · refine ⟨Fm (o, o) 0, ?_, ?_⟩
      · simp only [A, mem_iUnion, mem_image]
        refine ⟨(o, o), ?_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        refine ⟨hoY, hoY, htot.1 o hoY, fun z hz h1 h2 => Or.inl (htot.2.1 z hz o hoY h2 h1)⟩
      · intro s
        rw [hFval _ 0 ⟨le_rfl, zero_le_one⟩ s]
        simp [t4n_W, hm0, hvo]
    · obtain ⟨k, hkm, hrk⟩ := t4n_exists_k m hm0 r hr
      have hα : r - k ∈ Icc (0:ℝ) 1 := ⟨by linarith [hrk.1], by linarith [hrk.2]⟩
      refine ⟨Fm (y k, y (k + 1)) (r - k), ?_, ?_⟩
      · simp only [A, mem_iUnion, mem_image]
        refine ⟨(y k, y (k + 1)), ?_, r - k, hα, rfl⟩
        refine ⟨hyY k (by omega), hyY (k + 1) (by omega), hle k (k + 1) (by omega) (by omega), ?_⟩
        intro z hz h1 h2
        obtain ⟨j, hj, rfl⟩ := hYy z hz
        rcases le_or_gt j k with hjk | hjk
        · left
          exact htot.2.1 _ hz _ (hyY k (by omega)) (hle j k hjk (by omega)) h1
        · right
          exact htot.2.1 _ hz _ (hyY (k + 1) (by omega)) h2 (hle (k + 1) j (by omega) hj)
      · intro s
        rw [hFval _ _ hα s, t4n_W_form v y m k hkm r s hrk, hvy0]
        unfold t4n_D
        simp only
        ring
  refine ⟨surplusLE v tl th, A, hYfin.isCompact, htot, ?_, ?_, ?_, ?_, hinc⟩
  · have hPfin : Pset.Finite :=
      (hYfin.prod hYfin).subset (fun p hp => ⟨hp.1, hp.2.1⟩)
    refine hPfin.isCompact_biUnion (fun p _ => isCompact_Icc.image ?_)
    refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr (fun f => ?_)
    have : (fun α => ∫ ω, f ω ∂((Fm p α : ProbabilityMeasure X) : Measure X)) =
        fun α => (1 - t4n_cl α) * f p.1 + t4n_cl α * f p.2 := by
      funext α
      show ∫ ω, f ω ∂(pairLottery p.1 p.2 (t4n_cl α)) = _
      rw [t4n_pair_integral _ _ _ (hcl α)]
    rw [this]
    unfold t4n_cl
    fun_prop
  · intro a ha
    exact (hadjT.1 _ (hAadj a ha)).2
  · intro a ha b hb
    exact hadjT.2 _ (hAadj a ha) _ (hAadj b hb)
  · intro x
    have hdom : ∀ t ∈ Icc tl th, v x t ≤ v (y m) t := by
      intro t ht
      obtain ⟨j, -, hj⟩ := hopt' t t 1 ⟨zero_le_one, le_rfl⟩ ht ht x x (v x t) (v x t)
      have hp := t4n_menu_pay_eq tl th o v x x (v x t) (v x t) t ht le_rfl (by simp)
      rw [hp] at hj
      linarith
    have hxmono : ∀ tL ∈ Icc tl th, ∀ tH ∈ Icc tl th, tL ≤ tH → v x tL ≤ v x tH := by
      intro tL hL tH hH hLH
      by_cases hxo : x = o
      · rw [hxo, hvo, hvo]
      · exact (hsm x hxo).monotoneOn hL hH hLH
    have hWtop : ∀ t, t4n_W v y m m t = v (y m) t := by
      intro t; rw [t4n_W_top, hvy0, sub_zero]
    have hR : ∀ t ∈ Icc tl th, ∃ r, r ∈ Icc (0:ℝ) m ∧ t4n_W v y m r t = v x t := by
      intro t ht
      have := intermediate_value_Icc (Nat.cast_nonneg (α := ℝ) m)
        (t4n_W_cont_r v y m t).continuousOn
        (show v x t ∈ Icc (t4n_W v y m 0 t) (t4n_W v y m m t) by
          rw [t4n_W_zero, hWtop]; exact ⟨hv x t ht, hdom t ht⟩)
      obtain ⟨r, hr, hre⟩ := this
      exact ⟨r, hr, hre⟩
    have KL : ∀ tL tH, tL ∈ Ioo tl th → tH ∈ Ioo tl th → tL < tH → ∀ rL rH : ℝ,
        rL ∈ Icc (0:ℝ) m → rH ∈ Icc (0:ℝ) m → t4n_W v y m rL tL = v x tL →
        t4n_W v y m rH tH = v x tH → rL ≤ rH := by
      intro tL tH hL hH hLH rL rH hrL hrH heL heH
      by_contra hcon
      push Not at hcon
      have hm1 : 1 ≤ m := by
        have : (0:ℝ) < m := by linarith [hrH.1, hrL.2]
        exact_mod_cast this
      obtain ⟨k, hkm, hrk⟩ := t4n_exists_k m hm1 rL hrL
      have hLi := Ioo_subset_Icc_self hL
      have hHi := Ioo_subset_Icc_self hH
      have dL := hDpos k hkm tL hLi hL.1
      have dH := hDpos k hkm tH hHi hH.1
      have dLH := hDsm k hkm hLi hHi hLH
      set π := t4n_D v y k tL / t4n_D v y k tH with hπdef
      have hπ0 : 0 < π := div_pos dL dH
      have hπ1 : π ≤ 1 := (div_le_one dH).mpr dLH.le
      have hπD : π * t4n_D v y k tH = t4n_D v y k tL := by
        rw [hπdef]; field_simp
      obtain ⟨j, hj, hineq⟩ := hopt' tL tH π ⟨hπ0.le, hπ1⟩ hLi hHi (y m) x
        (v x tL + v (y m) tH - v x tH) (v x tL)
      have hpH := t4n_menu_pay_eq tl th o v (y m) x (v x tL + v (y m) tH - v x tH) (v x tL) tH hHi
        (by linarith) (by linarith [hxmono tL hLi tH hHi hLH.le])
      have hpL := t4n_menu_pay_ge tl th o v (y m) x (v x tL + v (y m) tH - v x tH) (v x tL) tL hLi
        (by linarith [hdom tH hHi]) (by linarith)
      rw [hpH] at hineq
      have hpL' := mul_le_mul_of_nonneg_left hpL (by linarith : (0:ℝ) ≤ 1 - π)
      have hφstep : ∀ l, l < m → (l < k → π * t4n_D v y l tH ≤ t4n_D v y l tL) ∧
          (k ≤ l → t4n_D v y l tL ≤ π * t4n_D v y l tH) := by
        intro l hl
        have pL := hDpos l hl tL hLi hL.1
        have pH := hDpos l hl tH hHi hH.1
        constructor
        · intro hlk
          have := hρ tL tH hL hH hLH l k hlk.le hkm
          rw [← hπdef] at this
          rwa [le_div_iff₀ pH] at this
        · intro hkl
          have := hρ tL tH hL hH hLH k l hkl hl
          rw [← hπdef] at this
          rwa [div_le_iff₀ pH] at this
      have hφ : v (y j) tL - π * v (y j) tH ≤ v (y k) tL - π * v (y k) tH := by
        rcases le_or_gt j k with hjk | hjk
        · have : ∀ d, d ≤ k - j → v (y (k - d)) tL - π * v (y (k - d)) tH ≤
              v (y k) tL - π * v (y k) tH := by
            intro d hd
            induction d with
            | zero => simp
            | succ d ih =>
              refine le_trans ?_ (ih (by omega))
              have h1 := (hφstep (k - (d + 1)) (by omega)).1 (by omega)
              have he : k - d = k - (d + 1) + 1 := by omega
              rw [he]
              unfold t4n_D at h1
              linarith
          have := this (k - j) le_rfl
          rwa [show k - (k - j) = j by omega] at this
        · have : ∀ d, k + d ≤ m → v (y (k + d)) tL - π * v (y (k + d)) tH ≤
              v (y k) tL - π * v (y k) tH := by
            intro d hd
            induction d with
            | zero => simp
            | succ d ih =>
              refine le_trans ?_ (ih (by omega))
              have h1 := (hφstep (k + d) (by omega)).2 (by omega)
              rw [show k + (d + 1) = k + d + 1 by omega]
              unfold t4n_D at h1
              linarith
          have := this (j - k) (by omega)
          rwa [show k + (j - k) = j by omega] at this
      have hWL := t4n_W_form v y m k hkm rL tL hrk
      have hWH := t4n_W_form v y m k hkm rL tH hrk
      rw [hvy0] at hWL hWH
      have hstr := t4n_W_strict v y m tH (fun l hl => hDpos l hl tH hHi hH.1) hcon hrH.1
        (lt_of_lt_of_le hcon hrL.2)
      rw [heH, hWH] at hstr
      rw [heL] at hWL
      have := mul_lt_mul_of_pos_left hstr hπ0
      have e : π * ((rL - k) * t4n_D v y k tH) = (rL - k) * t4n_D v y k tL := by
        rw [← hπD]; ring
      linarith
    choose! R hRmem hReq using hR
    have hint : ∀ t ∈ Ioo tl th, ∀ s ∈ Icc tl th,
        (t ≤ s → t4n_W v y m (R t) s ≤ v x s) ∧ (s ≤ t → v x s ≤ t4n_W v y m (R t) s) := by
      intro t ht s hs
      have hti := Ioo_subset_Icc_self ht
      have hcW := t4n_W_cont_t v y m (R t) (Icc tl th) hc
      constructor
      · intro hts
        have hup : ∀ s ∈ Icc t th, t4n_W v y m (R t) s ≤ v x s := by
          rcases eq_or_lt_of_le ht.2.le with h | h
          · exact absurd h ht.2.ne
          refine t4n_ext_le _ _ t th h (hcW.mono (Icc_subset_Icc ht.1.le le_rfl))
            ((hc x).mono (Icc_subset_Icc ht.1.le le_rfl)) ?_
          intro s' hs'
          have hs'i : s' ∈ Ioo tl th := ⟨lt_trans ht.1 hs'.1, hs'.2⟩
          have := KL t s' ht hs'i hs'.1 (R t) (R s') (hRmem t hti) (hRmem s' (Ioo_subset_Icc_self hs'i))
            (hReq t hti) (hReq s' (Ioo_subset_Icc_self hs'i))
          rw [← hReq s' (Ioo_subset_Icc_self hs'i)]
          exact t4n_W_mono v y m s' (fun l hl => hD0 l hl s' (Ioo_subset_Icc_self hs'i)) this
        exact hup s ⟨hts, hs.2⟩
      · intro hst
        have hlo : ∀ s ∈ Icc tl t, v x s ≤ t4n_W v y m (R t) s := by
          refine t4n_ext_le _ _ tl t ht.1 ((hc x).mono (Icc_subset_Icc le_rfl ht.2.le))
            (hcW.mono (Icc_subset_Icc le_rfl ht.2.le)) ?_
          intro s' hs'
          have hs'i : s' ∈ Ioo tl th := ⟨hs'.1, lt_trans hs'.2 ht.2⟩
          have := KL s' t hs'i ht hs'.2 (R s') (R t) (hRmem s' (Ioo_subset_Icc_self hs'i))
            (hRmem t hti) (hReq s' (Ioo_subset_Icc_self hs'i)) (hReq t hti)
          rw [← hReq s' (Ioo_subset_Icc_self hs'i)]
          exact t4n_W_mono v y m s' (fun l hl => hD0 l hl s' (Ioo_subset_Icc_self hs'i)) this
        exact hlo s ⟨hs.1, hst⟩
    have hcovr : ∀ t0 ∈ Icc tl th, ∃ r ∈ Icc (0:ℝ) m, ∀ s ∈ Icc tl th,
        (t0 ≤ s → t4n_W v y m r s ≤ v x s) ∧ (s ≤ t0 → v x s ≤ t4n_W v y m r s) := by
      intro t0 ht0'
      set T := R '' Ioo tl th with hT
      have hTne : T.Nonempty := ⟨_, ⟨_, ht0, rfl⟩⟩
      have hTsub : T ⊆ Icc (0:ℝ) m := by
        rintro _ ⟨t, ht, rfl⟩; exact hRmem t (Ioo_subset_Icc_self ht)
      have hTcl : closure T ⊆ Icc (0:ℝ) m := isClosed_Icc.closure_subset_iff.mpr hTsub
      rcases eq_or_lt_of_le ht0'.1 with h1 | h1
      · -- t0 = tl
        rw [← h1]
        have hbdd : BddBelow T := ⟨0, fun r hr => (hTsub hr).1⟩
        refine ⟨sInf T, hTcl (csInf_mem_closure hTne hbdd), fun s hs => ⟨fun _ => ?_, fun hst => ?_⟩⟩
        · refine t4n_ext_le _ _ tl th htt (t4n_W_cont_t v y m _ _ hc) (hc x) ?_ s hs
          intro s' hs'
          rw [← hReq s' (Ioo_subset_Icc_self hs')]
          exact t4n_W_mono v y m s' (fun l hl => hD0 l hl s' (Ioo_subset_Icc_self hs'))
            (csInf_le hbdd ⟨s', hs', rfl⟩)
        · have hs0 : s = tl := le_antisymm hst hs.1
          rw [hs0]
          have hC : IsClosed {r : ℝ | v x tl ≤ t4n_W v y m r tl} :=
            isClosed_le continuous_const (t4n_W_cont_r v y m tl)
          have hTC : T ⊆ {r : ℝ | v x tl ≤ t4n_W v y m r tl} := by
            rintro _ ⟨t, ht, rfl⟩
            exact (hint t ht tl ⟨le_rfl, htt.le⟩).2 ht.1.le
          exact hC.closure_subset_iff.mpr hTC (csInf_mem_closure hTne hbdd)
      rcases eq_or_lt_of_le ht0'.2 with h2 | h2
      · -- t0 = th
        rw [h2]
        have hbdd : BddAbove T := ⟨m, fun r hr => (hTsub hr).2⟩
        refine ⟨sSup T, hTcl (csSup_mem_closure hTne hbdd), fun s hs => ⟨fun hts => ?_, fun _ => ?_⟩⟩
        · have hs0 : s = th := le_antisymm hs.2 hts
          rw [hs0]
          have hC : IsClosed {r : ℝ | t4n_W v y m r th ≤ v x th} :=
            isClosed_le (t4n_W_cont_r v y m th) continuous_const
          have hTC : T ⊆ {r : ℝ | t4n_W v y m r th ≤ v x th} := by
            rintro _ ⟨t, ht, rfl⟩
            exact (hint t ht th ⟨htt.le, le_rfl⟩).1 ht.2.le
          exact hC.closure_subset_iff.mpr hTC (csSup_mem_closure hTne hbdd)
        · refine t4n_ext_le _ _ tl th htt (hc x) (t4n_W_cont_t v y m _ _ hc) ?_ s hs
          intro s' hs'
          rw [← hReq s' (Ioo_subset_Icc_self hs')]
          exact t4n_W_mono v y m s' (fun l hl => hD0 l hl s' (Ioo_subset_Icc_self hs'))
            (le_csSup hbdd ⟨s', hs', rfl⟩)
      · exact ⟨R t0, hRmem t0 ht0', hint t0 ⟨h1, h2⟩⟩
    intro t0 ht0'
    obtain ⟨r, hr, hcr⟩ := hcovr t0 ht0'
    obtain ⟨a, ha, hav⟩ := hlot r hr
    refine ⟨a, ha, fun s hs => ?_⟩
    rw [hav s]
    exact hcr s hs
