-- Prove2me | solution 1 for XinMartingaleInventory.Minimax.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:43:41.122677+00:00
-- url     : https://prove2.me/submissions/adcbb65a-0950-45d8-a450-d239d5b9864a

import Definitions.hex_0e.hex_8e.Def_XinMartingaleInventory_Minimax_constructions
import Definitions.hex_55.hex_1a.Def_XinMartingaleInventory_Minimax_continuation

open Set Filter Topology

namespace XinL4

theorem conv_of_rderiv (p q : ℝ) (f D : ℝ → ℝ) (hc : ContinuousOn f (Ioo p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivWithinAt f (D x) (Ici x) x)
    (hm : MonotoneOn D (Ioo p q)) : ConvexOn ℝ (Ioo p q) f := by
  refine convexOn_of_slope_mono_adjacent (convex_Ioo p q) ?_
  intro x y z hx hz hxy hyz
  have hy : y ∈ Ioo p q := ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  have sub1 : Icc x y ⊆ Ioo p q := fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
  have sub2 : Icc y z ⊆ Ioo p q := fun t ht => ⟨hy.1.trans_le ht.1, ht.2.trans_lt hz.2⟩
  have h1 : f y ≤ f x + D y * (y - x) := by
    refine image_le_of_deriv_right_le_deriv_boundary (f' := D) (B := fun t => f x + D y * (t - x))
      (B' := fun _ => D y) (hc.mono sub1) (fun t ht => hd t (sub1 (Ico_subset_Icc_self ht)))
      (by simp) (by fun_prop) (fun t _ => ?_) (fun t ht => ?_) ⟨hxy.le, le_rfl⟩
    · exact (((hasDerivAt_id t).sub_const x).const_mul (D y)).const_add (f x) |>.hasDerivWithinAt
        |>.congr_deriv (by simp)
    · exact hm (sub1 (Ico_subset_Icc_self ht)) hy ht.2.le
  have h2 : -f z ≤ -f y - D y * (z - y) := by
    refine image_le_of_deriv_right_le_deriv_boundary (f := fun t => -f t) (f' := fun t => -D t)
      (B := fun t => -f y - D y * (t - y))
      (B' := fun _ => -D y) (hc.mono sub2).neg (fun t ht => (hd t (sub2 (Ico_subset_Icc_self ht))).neg)
      (by simp) (by fun_prop) (fun t _ => ?_) (fun t ht => ?_) ⟨hyz.le, le_rfl⟩
    · exact (((hasDerivAt_id t).sub_const y).const_mul (D y)).const_sub (-f y) |>.hasDerivWithinAt
        |>.congr_deriv (by simp)
    · exact neg_le_neg (hm hy (sub2 (Ico_subset_Icc_self ht)) ht.1)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ z - y by linarith),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ y - x by linarith)]


open XinMartingaleInventory.Minimax

theorem A_step (U b : ℚ) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : -1 ≤ j) (h2 : j ≤ N) :
    A U b (N+1) j = A U b (N+1) (j+1) * ((j+1)/(b+(j+1))) := by
  have hpos : (0:ℚ) < b + (j+1) := by
    have : (0:ℚ) ≤ (j:ℚ)+1 := by exact_mod_cast (by omega : (0:ℤ) ≤ j+1)
    linarith
  rcases eq_or_lt_of_le h2 with h | h
  · subst h
    simp only [A, Nat.cast_add, Nat.cast_one]
    rw [if_neg (by omega), if_pos (by simp)]
    have : Finset.Icc ((N:ℤ)+1) ((N:ℤ)+1-1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.prod_empty]
    push_cast
    have : (0:ℚ) < (N:ℚ)+1 := by positivity
    field_simp
  · simp only [A, Nat.cast_add, Nat.cast_one]
    rw [if_neg (by omega), if_neg (by omega)]
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (show j+1 ≤ (N:ℤ)+1-1 by omega),
      Finset.prod_insert (by simp)]
    push_cast
    ring

theorem A_neg_one (U b : ℚ) (N : ℕ) : A U b (N+1) (-1) = 0 := by
  simp only [A]
  rw [if_neg (by omega)]
  rw [Finset.prod_eq_zero (i := 0) (by simp) (by simp), mul_zero]

theorem A_pos (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : 0 ≤ j) (h2 : j ≤ N+1) :
    0 < A U b (N+1) j := by
  simp only [A]
  split_ifs with h
  · push_cast; positivity
  · refine mul_pos hU (Finset.prod_pos fun k hk => ?_)
    have : (1:ℚ) ≤ k := by exact_mod_cast (by simp at hk; omega : (1:ℤ) ≤ k)
    exact div_pos (by linarith) (by linarith)

theorem A_mono_step (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : -1 ≤ j)
    (h2 : j ≤ N) : A U b (N+1) j ≤ A U b (N+1) (j+1) := by
  rw [A_step U b hb N j h1 h2]
  have hp := A_pos U b hU hb N (j+1) (by omega) (by omega)
  have h0 : (0:ℚ) ≤ (j:ℚ)+1 := by exact_mod_cast (by omega : (0:ℤ) ≤ j+1)
  have : ((j:ℚ)+1)/(b+((j:ℚ)+1)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  nlinarith [div_nonneg h0 (show (0:ℚ) ≤ b+((j:ℚ)+1) by linarith)]

theorem mono_of_step (e : ℤ → ℝ) (lo hi : ℤ) (h : ∀ i, lo ≤ i → i < hi → e i ≤ e (i+1)) :
    ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → e i ≤ e j := by
  intro i j hi' hij hj
  induction j, hij using Int.leInduction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (h k (by omega) (by omega))

theorem exists_step (p : ℕ → Prop) (M : ℕ) (h0 : p 0) (hM : ¬ p M) :
    ∃ i < M, p i ∧ ¬ p (i+1) := by
  induction M with
  | zero => exact absurd h0 hM
  | succ M ih =>
    by_cases h : p M
    · exact ⟨M, by omega, h, hM⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih h
      exact ⟨i, by omega, h1, h2⟩

theorem a_mono (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (i j : ℤ) (h1 : -1 ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ N+1) : (A U b (N+1) i : ℝ) ≤ (A U b (N+1) j : ℝ) :=
  mono_of_step (fun j => (A U b (N+1) j : ℝ)) (-1) (N+1)
    (fun k hk1 hk2 => by exact_mod_cast A_mono_step U b hU hb N k hk1 (by omega)) i j h1 h2 h3

theorem a_pos (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : 0 ≤ j) (h2 : j ≤ N+1) :
    (0:ℝ) < (A U b (N+1) j : ℝ) := by exact_mod_cast A_pos U b hU hb N j h1 h2

theorem A_top (U b : ℚ) (N : ℕ) : A U b (N+1) N = U := by
  simp only [A]
  rw [if_neg (by omega)]
  rw [Finset.Icc_eq_empty (by push_cast; omega), Finset.prod_empty, mul_one]

theorem B_eq (U b : ℚ) (N : ℕ) (j : ℤ) :
    (B U b (N+1) j : ℝ) = (j:ℝ) / ((b:ℝ)+((N:ℝ)+1)) * (A U b (N+1) j : ℝ) := by
  simp only [B]; push_cast; ring

theorem B_step (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : 0 ≤ j) (h2 : j ≤ N) :
    (B U b (N+1) j : ℝ) < (B U b (N+1) (j+1) : ℝ) := by
  rw [B_eq, B_eq]
  have ha := a_mono U b hU hb N j (j+1) (by omega) (by omega) (by omega)
  have hp := a_pos U b hU hb N (j+1) (by omega) (by omega)
  have hj : (0:ℝ) ≤ j := by exact_mod_cast h1
  have hbT : (0:ℝ) < (b:ℝ)+((N:ℝ)+1) := by
    have : (0:ℝ) < b := by exact_mod_cast hb
    positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hbT]
  push_cast
  nlinarith

theorem B_zero (U b : ℚ) (N : ℕ) : (B U b (N+1) 0 : ℝ) = 0 := by simp [B]

theorem B_top (U b : ℚ) (hb : 0 < b) (N : ℕ) : (B U b (N+1) ((N:ℤ)+1) : ℝ) = U := by
  simp only [B, A]
  rw [if_pos (by push_cast; ring)]
  have : (0:ℚ) < (N:ℚ)+1 := by positivity
  push_cast
  field_simp

theorem B_mono (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (i j : ℤ) (h1 : 0 ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ N+1) : (B U b (N+1) i : ℝ) ≤ (B U b (N+1) j : ℝ) :=
  mono_of_step (fun j => (B U b (N+1) j : ℝ)) 0 (N+1)
    (fun k hk1 hk2 => (B_step U b hU hb N k hk1 (by omega)).le) i j h1 h2 h3

theorem gamma_spec (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) : 0 ≤ gamma U b N d ∧ gamma U b N d ≤ N ∧
      d ≤ (A U b (N+1) (gamma U b N d) : ℝ) := by
  by_cases h0 : N = 0 ∨ d = 0
  · have hg : gamma U b N d = 0 := by simp [gamma, h0]
    rw [hg]
    refine ⟨le_rfl, by omega, ?_⟩
    rcases h0 with h0 | h0
    · subst h0
      have h := A_top U b 0
      simp only [Nat.cast_zero, zero_add] at h
      simpa [h] using hdU
    · rw [h0]; exact (a_pos U b hU hb N 0 le_rfl (by omega)).le
  · push_neg at h0
    have hd : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0.2)
    obtain ⟨i, hi, h1, h2⟩ := exists_step (fun i : ℕ => (A U b (N+1) ((i:ℤ)-1) : ℝ) < d) (N+1)
      (by simpa [A_neg_one] using hd)
      (by simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, A_top, not_lt]; exact hdU)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, not_lt] at h2
    have hg : gamma U b N d = i := by
      simp only [gamma, h0.1, h0.2, or_self, if_false]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
      · rw [if_pos ⟨h1, h2⟩]
      · intro k hk hki
        rw [Finset.mem_range] at hk
        rw [if_neg]
        rintro ⟨hk1, hk2⟩
        rcases lt_or_gt_of_ne hki with hlt | hlt
        · have := a_mono U b hU hb N k ((i:ℤ)-1) (by omega) (by omega) (by omega)
          linarith
        · have := a_mono U b hU hb N i ((k:ℤ)-1) (by omega) (by omega) (by omega)
          linarith
    rw [hg]
    exact ⟨by omega, by omega, h2⟩

theorem upsilon_spec (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (x : ℝ) (j : ℤ) (hj0 : 0 ≤ j)
    (hjN : j ≤ N) (hxU : x < U) (h1 : (B U b (N+1) j : ℝ) ≤ x) (h2 : x < (B U b (N+1) (j+1) : ℝ)) :
    upsilon U b N x = j := by
  by_cases hN : N = 0
  · subst hN; simp [upsilon]; omega
  simp only [upsilon, hN, if_false, if_neg hxU.ne]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat, by omega⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by omega))]
  · rw [if_pos ⟨h1, h2⟩]
  · intro k hk hki
    rw [Finset.mem_range] at hk
    rw [if_neg]
    rintro ⟨hk1, hk2⟩
    rcases lt_or_gt_of_ne hki with hlt | hlt
    · have := B_mono U b hU hb N ((k:ℤ)+1) i (by omega) (by omega) (by omega)
      linarith
    · have := B_mono U b hU hb N ((i:ℤ)+1) k (by omega) (by omega) (by omega)
      linarith

noncomputable def sg (U b : ℚ) (N : ℕ) (g : ℤ) (d : ℝ) (j : ℤ) : ℝ :=
  if j < g then -(b:ℝ) else ((N:ℝ)+1) - ((b:ℝ)+((N:ℝ)+1)) / (A U b (N+1) j : ℝ) * d

noncomputable def kp (U b : ℚ) (N : ℕ) (g : ℤ) (d : ℝ) (j : ℤ) : ℝ :=
  if j < g then ((b:ℝ)+((N:ℝ)+1)) * (B U b (N+1) g : ℝ) + (((N:ℝ)+1)*b - ((b:ℝ)+1)*g)*d
  else (((N:ℝ)+1) - j) * b * d

noncomputable def cc (U b : ℚ) (N : ℕ) (g : ℤ) (j : ℤ) : ℝ := if j < g then 0 else (B U b (N+1) j : ℝ)

theorem glue (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (g : ℤ) (hg : 0 ≤ g) (d : ℝ) (k : ℤ)
    (hk1 : g - 1 ≤ k) (hk2 : k ≤ N) :
    sg U b N g d k * cc U b N g (k+1) + kp U b N g d k =
      sg U b N g d (k+1) * cc U b N g (k+1) + kp U b N g d (k+1) := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hN : (0:ℝ) ≤ N := by positivity
  by_cases hkg : k < g
  · have hk : k = g - 1 := by omega
    subst hk
    simp only [sg, kp, cc, sub_add_cancel, if_pos hkg, lt_irrefl, if_false]
    have hp := a_pos U b hU hb N g hg (by omega)
    rw [B_eq]
    field_simp
    ring
  · have h1 : ¬ k + 1 < g := by omega
    simp only [sg, kp, cc, if_neg hkg, if_neg h1]
    have hs : (A U b (N+1) k : ℝ) = (A U b (N+1) (k+1) : ℝ) * (((k:ℝ)+1)/((b:ℝ)+((k:ℝ)+1))) := by
      rw [A_step U b hb N k (by omega) hk2]; push_cast; ring
    have hp := a_pos U b hU hb N (k+1) (by omega) (by omega)
    have hk0 : (0:ℝ) ≤ k := by exact_mod_cast (by omega : (0:ℤ) ≤ k)
    rw [hs, B_eq]
    field_simp
    push_cast
    ring

theorem piece_open (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) (j : ℤ) (hj1 : gamma U b N d - 1 ≤ j) (hj2 : j ≤ N) (t : ℝ)
    (ht1 : cc U b N (gamma U b N d) j ≤ t) (ht2 : t < cc U b N (gamma U b N d) (j+1)) :
    explicitG U b (N+1) t d = sg U b N (gamma U b N d) d j * t + kp U b N (gamma U b N d) d j := by
  obtain ⟨hg0, hgN, hga⟩ := gamma_spec U b hU hb N d hd0 hdU
  set g := gamma U b N d with hgdef
  have hc1 : cc U b N g (j+1) = (B U b (N+1) (j+1) : ℝ) := by
    simp only [cc]; rw [if_neg (by omega)]
  have htU : t < U := by
    rw [hc1] at ht2
    have := B_mono U b hU hb N (j+1) (N+1) (by omega) (by omega) le_rfl
    rw [B_top U b hb N] at this
    linarith
  simp only [explicitG, add_tsub_cancel_right, if_neg htU.ne, ← hgdef]
  by_cases hjg : j < g
  · have hj : j = g - 1 := by omega
    subst hj
    rw [hc1, sub_add_cancel] at ht2
    rw [if_pos ht2]
    simp only [F, sg, kp, if_pos hjg, sub_add_cancel]
    push_cast
    ring
  · have hgj := B_mono U b hU hb N g j hg0 (by omega) (by omega)
    have ht1' : (B U b (N+1) j : ℝ) ≤ t := by simpa [cc, hjg] using ht1
    rw [if_neg (by linarith)]
    rw [upsilon_spec U b hU hb N t j (by omega) hj2 htU ht1' (hc1 ▸ ht2)]
    simp only [G, sg, kp, if_neg hjg]
    push_cast
    ring

theorem B_nonneg (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (j : ℤ) (h1 : 0 ≤ j) (h2 : j ≤ N+1) :
    (0:ℝ) ≤ (B U b (N+1) j : ℝ) := by
  have := B_mono U b hU hb N 0 j le_rfl h1 h2
  rwa [B_zero] at this

theorem cc_mono (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (g : ℤ) (hg : 0 ≤ g) (i j : ℤ)
    (h1 : g - 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ N+1) : cc U b N g i ≤ cc U b N g j := by
  refine mono_of_step (cc U b N g) (g-1) (N+1) (fun k hk1 hk2 => ?_) i j h1 h2 h3
  by_cases hk : k < g
  · simp only [cc, if_pos hk]
    split_ifs
    · exact le_rfl
    · exact B_nonneg U b hU hb N (k+1) (by omega) (by omega)
  · simp only [cc, if_neg hk, if_neg (show ¬ k + 1 < g by omega)]
    exact (B_step U b hU hb N k (by omega) (by omega)).le

theorem sg_mono (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) (i j : ℤ) (h1 : gamma U b N d - 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ N+1) :
    sg U b N (gamma U b N d) d i ≤ sg U b N (gamma U b N d) d j := by
  obtain ⟨hg0, hgN, hga⟩ := gamma_spec U b hU hb N d hd0 hdU
  set g := gamma U b N d
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hbT : (0:ℝ) < (b:ℝ)+((N:ℝ)+1) := by positivity
  refine mono_of_step (sg U b N g d) (g-1) (N+1) (fun k hk1 hk2 => ?_) i j h1 h2 h3
  by_cases hk : k < g
  · have hk' : k + 1 = g := by omega
    simp only [sg, if_pos hk, hk', lt_irrefl, if_false]
    have hp := a_pos U b hU hb N g hg0 (by omega)
    have : ((b:ℝ)+((N:ℝ)+1)) / (A U b (N+1) g : ℝ) * d ≤ (b:ℝ)+((N:ℝ)+1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]; nlinarith
    linarith
  · simp only [sg, if_neg hk, if_neg (show ¬ k + 1 < g by omega)]
    have hp := a_pos U b hU hb N k (by omega) (by omega)
    have hm := a_mono U b hU hb N k (k+1) (by omega) (by omega) (by omega)
    have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hbT.le hp hm) hd0
    linarith

theorem piece (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hdU : d ≤ U) (j : ℤ) (hj1 : gamma U b N d - 1 ≤ j) (hj2 : j ≤ N) (t : ℝ)
    (ht : t ∈ Icc (cc U b N (gamma U b N d) j) (cc U b N (gamma U b N d) (j+1))) :
    explicitG U b (N+1) t d = sg U b N (gamma U b N d) d j * t + kp U b N (gamma U b N d) d j := by
  obtain ⟨hg0, hgN, hga⟩ := gamma_spec U b hU hb N d hd0 hdU
  rcases ht.2.lt_or_eq with h | h
  · exact piece_open U b hU hb N d hd0 hdU j hj1 hj2 t ht.1 h
  rw [h, glue U b hU hb N _ hg0 d j hj1 hj2]
  have hc1 : cc U b N (gamma U b N d) (j+1) = (B U b (N+1) (j+1) : ℝ) := by
    simp only [cc]; rw [if_neg (by omega)]
  by_cases hjN : j = N
  · subst hjN
    rw [hc1, B_top U b hb N]
    simp only [explicitG, if_pos rfl, G, sg, kp, if_neg (show ¬ (N:ℤ) + 1 < gamma U b N d by omega)]
    push_cast
    ring
  · refine piece_open U b hU hb N d hd0 hdU (j+1) (by omega) (by omega) _ le_rfl ?_
    rw [hc1]
    simp only [cc, if_neg (show ¬ j + 1 + 1 < gamma U b N d by omega)]
    exact B_step U b hU hb N (j+1) (by omega) (by omega)

theorem coverR (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (g : ℤ) (hg0 : 0 ≤ g) (hgN : g ≤ N)
    (x : ℝ) (hx0 : 0 ≤ x) (hxU : x < U) :
    ∃ j, g - 1 ≤ j ∧ j ≤ N ∧ cc U b N g j ≤ x ∧ x < cc U b N g (j+1) := by
  obtain ⟨i, hi, h1, h2⟩ := exists_step (fun i : ℕ => cc U b N g (g-1+i) ≤ x) ((N:ℤ)+2-g).toNat
    (by simp [cc, hx0]) (by
      simp only [not_le]
      rw [show g - 1 + (((N:ℤ)+2-g).toNat : ℤ) = (N:ℤ)+1 by omega]
      simp only [cc, if_neg (show ¬ (N:ℤ)+1 < g by omega), B_top U b hb N, hxU])
  refine ⟨g-1+i, by omega, by omega, h1, ?_⟩
  simpa [add_assoc] using h2

theorem coverL (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (N : ℕ) (g : ℤ) (hg0 : 0 ≤ g) (hgN : g ≤ N)
    (x : ℝ) (hx0 : 0 < x) (hxU : x ≤ U) :
    ∃ j, g - 1 ≤ j ∧ j ≤ N ∧ cc U b N g j < x ∧ x ≤ cc U b N g (j+1) := by
  obtain ⟨i, hi, h1, h2⟩ := exists_step (fun i : ℕ => cc U b N g (g-1+i) < x) ((N:ℤ)+2-g).toNat
    (by simp [cc, hx0]) (by
      simp only [not_lt]
      rw [show g - 1 + (((N:ℤ)+2-g).toNat : ℤ) = (N:ℤ)+1 by omega]
      simp only [cc, if_neg (show ¬ (N:ℤ)+1 < g by omega), B_top U b hb N, hxU])
  refine ⟨g-1+i, by omega, by omega, h1, ?_⟩
  simpa [add_assoc] using h2

end XinL4

open XinMartingaleInventory.Minimax XinL4 in
theorem solution (U b : ℚ) (hU : 0 < U) (hb : 0 < b) (T : ℕ) (hT : 1 ≤ T) (d : ℝ) (hd : d ∈ Set.Icc 0 (U : ℝ)) :
    ContinuousOn (fun x => explicitG U b T x d) (Set.Ioo 0 (U : ℝ)) ∧
    ConvexOn ℝ (Set.Ioo 0 (U : ℝ)) (fun x => explicitG U b T x d) ∧
    ContinuousWithinAt (fun x => explicitG U b T x d) (Set.Ici 0) 0 ∧
    ContinuousWithinAt (fun x => explicitG U b T x d) (Set.Iic (U : ℝ)) (U : ℝ) := by
  obtain ⟨N, rfl⟩ : ∃ N, T = N + 1 := ⟨T - 1, by omega⟩
  obtain ⟨hd0, hdU⟩ := hd
  obtain ⟨hg0, hgN, hga⟩ := gamma_spec U b hU hb N d hd0 hdU
  set g := gamma U b N d with hgdef
  set f := fun x => explicitG U b (N+1) x d with hf
  have hUR : (0:ℝ) < U := by exact_mod_cast hU
  have hpc : ∀ j, g - 1 ≤ j → j ≤ N → ∀ t ∈ Icc (cc U b N g j) (cc U b N g (j+1)),
      f t = sg U b N g d j * t + kp U b N g d j :=
    fun j h1 h2 t ht => piece U b hU hb N d hd0 hdU j h1 h2 t ht
  have aff : ∀ j, Continuous (fun t : ℝ => sg U b N g d j * t + kp U b N g d j) := by
    intro j; fun_prop
  have cR : ∀ x : ℝ, 0 ≤ x → x < U → ContinuousWithinAt f (Ici x) x := by
    intro x hx0 hxU
    obtain ⟨j, h1, h2, h3, h4⟩ := coverR U b hU hb N g hg0 hgN x hx0 hxU
    refine (aff j).continuousWithinAt.congr_of_eventuallyEq ?_ (hpc j h1 h2 x ⟨h3, h4.le⟩)
    exact Filter.eventually_of_mem (Icc_mem_nhdsGE h4) fun t ht => hpc j h1 h2 t ⟨h3.trans ht.1, ht.2⟩
  have cL : ∀ x : ℝ, 0 < x → x ≤ U → ContinuousWithinAt f (Iic x) x := by
    intro x hx0 hxU
    obtain ⟨j, h1, h2, h3, h4⟩ := coverL U b hU hb N g hg0 hgN x hx0 hxU
    refine (aff j).continuousWithinAt.congr_of_eventuallyEq ?_ (hpc j h1 h2 x ⟨h3.le, h4⟩)
    exact Filter.eventually_of_mem (Icc_mem_nhdsLE h3) fun t ht => hpc j h1 h2 t ⟨ht.1, ht.2.trans h4⟩
  have hcont : ContinuousOn f (Ioo 0 (U:ℝ)) := fun x hx =>
    (continuousAt_iff_continuous_left_right.2 ⟨cL x hx.1 hx.2.le, cR x hx.1.le hx.2⟩).continuousWithinAt
  refine ⟨hcont, ?_, cR 0 le_rfl hUR, cL U hUR le_rfl⟩
  let D : ℝ → ℝ := fun x => sg U b N g d
    (if x < (B U b (N+1) g : ℝ) then g - 1 else upsilon U b N x)
  have hD : ∀ x j, g - 1 ≤ j → j ≤ N → cc U b N g j ≤ x → x < cc U b N g (j+1) →
      D x = sg U b N g d j := by
    intro x j h1 h2 h3 h4
    have hc1 : cc U b N g (j+1) = (B U b (N+1) (j+1) : ℝ) := by
      simp only [cc]; rw [if_neg (by omega)]
    by_cases hjg : j < g
    · have hj : j = g - 1 := by omega
      subst hj
      rw [hc1, sub_add_cancel] at h4
      simp only [D, if_pos h4]
    · have hgj := B_mono U b hU hb N g j hg0 (by omega) (by omega)
      have h3' : (B U b (N+1) j : ℝ) ≤ x := by simpa [cc, hjg] using h3
      have hxU : x < U := by
        have := B_mono U b hU hb N (j+1) (N+1) (by omega) (by omega) le_rfl
        rw [B_top U b hb N] at this
        linarith
      simp only [D, if_neg (show ¬ x < (B U b (N+1) g : ℝ) by linarith)]
      rw [upsilon_spec U b hU hb N x j (by omega) h2 hxU h3' (hc1 ▸ h4)]
  refine conv_of_rderiv 0 U f D hcont (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · obtain ⟨j, h1, h2, h3, h4⟩ := coverR U b hU hb N g hg0 hgN x hx.1.le hx.2
    rw [hD x j h1 h2 h3 h4]
    refine HasDerivWithinAt.congr_of_eventuallyEq ?_
      (Filter.eventually_of_mem (Icc_mem_nhdsGE h4) fun t ht => hpc j h1 h2 t ⟨h3.trans ht.1, ht.2⟩)
      (hpc j h1 h2 x ⟨h3, h4.le⟩)
    exact (((hasDerivAt_id x).const_mul (sg U b N g d j)).add_const (kp U b N g d j)).hasDerivWithinAt
      |>.congr_deriv (by simp)
  · obtain ⟨j, h1, h2, h3, h4⟩ := coverR U b hU hb N g hg0 hgN x hx.1.le hx.2
    obtain ⟨k, k1, k2, k3, k4⟩ := coverR U b hU hb N g hg0 hgN y hy.1.le hy.2
    rw [hD x j h1 h2 h3 h4, hD y k k1 k2 k3 k4]
    have hjk : j ≤ k := by
      by_contra hc
      have := cc_mono U b hU hb N g hg0 (k+1) j (by omega) (by omega) (by omega)
      linarith
    exact sg_mono U b hU hb N d hd0 hdU j k h1 hjk (by omega)
