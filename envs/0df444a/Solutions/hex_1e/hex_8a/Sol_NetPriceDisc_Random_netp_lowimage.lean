-- Prove2me | solution 1 for NetPriceDisc.Random.netp_lowimage
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T20:05:14.20417+00:00
-- url     : https://prove2.me/submissions/33c99bae-03fb-4cd5-b01b-5c11109ba45c

import Mathlib
set_option autoImplicit false

namespace LowImg

def arcsOf {n k : ℕ} (w : Fin k → Bool) (v : Fin (k + 1) → Fin n) (t : Fin k) : Fin n × Fin n :=
  if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ)

lemma im_cons {n k : ℕ} (x : Fin n) (u : Fin (k + 1) → Fin n) :
    Finset.univ.image (Fin.cons x u : Fin (k + 2) → Fin n) = insert x (Finset.univ.image u) := by
  ext y
  simp [Fin.exists_fin_succ, @eq_comm _ x y]

lemma arcs_succ {n k : ℕ} (w : Fin (k + 1) → Bool) (x : Fin n) (u : Fin (k + 1) → Fin n)
    (t : Fin k) :
    arcsOf w (Fin.cons x u : Fin (k + 2) → Fin n) t.succ = arcsOf (fun s => w s.succ) u t := by
  simp only [arcsOf]
  rfl

lemma arcs_zero {n k : ℕ} (w : Fin (k + 1) → Bool) (x : Fin n) (u : Fin (k + 1) → Fin n) :
    arcsOf w (Fin.cons x u : Fin (k + 2) → Fin n) 0 = if w 0 then (u 0, x) else (x, u 0) := by
  simp [arcsOf]

lemma card_im_le : ∀ (k : ℕ) {n : ℕ} (w : Fin k → Bool) (v : Fin (k + 1) → Fin n),
    (Finset.univ.image v).card ≤ (Finset.univ.image (arcsOf w v)).card + 1 := by
  intro k
  induction k with
  | zero =>
    intro n w v
    calc _ ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_image_le
      _ = 1 := by simp
      _ ≤ _ := by omega
  | succ k ih =>
    intro n w v
    obtain ⟨x, u, rfl⟩ : ∃ (x : Fin n) (u : Fin (k + 1) → Fin n), v = Fin.cons x u :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have harc : Finset.univ.image (arcsOf w (Fin.cons x u : Fin (k + 2) → Fin n)) =
        insert (arcsOf w (Fin.cons x u : Fin (k + 2) → Fin n) 0)
          (Finset.univ.image (arcsOf (fun s => w s.succ) u)) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨t, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun s => Or.inr ⟨s, ?_⟩) t
        exact (arcs_succ w x u s).symm
      · rintro (rfl | ⟨s, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨s.succ, arcs_succ w x u s⟩
    have ih' := ih (fun s => w s.succ) u
    rw [im_cons, harc]
    by_cases hx : x ∈ Finset.univ.image u
    · rw [Finset.insert_eq_of_mem hx]
      have : (Finset.univ.image (arcsOf (fun s => w s.succ) u)).card ≤
          (insert (arcsOf w (Fin.cons x u : Fin (k + 2) → Fin n) 0)
            (Finset.univ.image (arcsOf (fun s => w s.succ) u))).card :=
        Finset.card_le_card (Finset.subset_insert _ _)
      omega
    · rw [Finset.card_insert_of_notMem hx]
      have hna : arcsOf w (Fin.cons x u : Fin (k + 2) → Fin n) 0 ∉
          Finset.univ.image (arcsOf (fun s => w s.succ) u) := by
        intro h
        obtain ⟨t, ht⟩ := Finset.mem_image.1 h
        rw [arcs_zero] at ht
        apply hx
        have h1 : (arcsOf (fun s => w s.succ) u t).1 ∈ Finset.univ.image u := by
          unfold arcsOf; split_ifs
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : (arcsOf (fun s => w s.succ) u t).2 ∈ Finset.univ.image u := by
          unfold arcsOf; split_ifs
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have ht2 := ht.2
        split_ifs at ht2
        · have e : (arcsOf (fun s => w s.succ) u t).2 = x := by rw [ht2]
          rw [e] at h2; exact h2
        · have e : (arcsOf (fun s => w s.succ) u t).1 = x := by rw [ht2]
          rw [e] at h1; exact h1
      rw [Finset.card_insert_of_notMem hna]
      omega

end LowImg

namespace LowImg

noncomputable def Bf (n k : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  if j + 1 ≤ k then q ^ (j - 1) * ∏ i ∈ Finset.Ico j (k - 1), (((n : ℝ) - i) * q) else 0

lemma Bf_nonneg (n k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hkn : k < n) (j : ℕ) : 0 ≤ Bf n k q j := by
  unfold Bf
  split_ifs with h
  · apply mul_nonneg (pow_nonneg hq0 _)
    apply Finset.prod_nonneg
    intro i hi
    have h1 := (Finset.mem_Ico.1 hi).2
    apply mul_nonneg _ hq0
    have : (i : ℝ) < n := by exact_mod_cast (by omega : i < n)
    linarith
  · exact le_rfl

lemma T_le (n k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hkn : k < n) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ((j : ℝ) - 1) * Bf n k q j + ((n : ℝ) - j) * Bf n k q (j + 1) ≤ ((k : ℝ) - 1) * Bf n k q j := by
  have hB := Bf_nonneg n k q hq0 hkn
  by_cases h1 : j + 1 ≤ k
  · by_cases h2 : j + 2 ≤ k
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have e : ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) * Bf n k q (m + 1 + 1) = Bf n k q (m + 1) := by
        unfold Bf
        rw [if_pos h1, if_pos h2]
        have : Finset.Ico (m + 1) (k - 1) = insert (m + 1) (Finset.Ico (m + 1 + 1) (k - 1)) := by
          ext i; simp; omega
        rw [this, Finset.prod_insert (by simp)]
        simp only [Nat.add_sub_cancel]
        rw [pow_succ]
        ring
      rw [e]
      have hj : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
        have : m + 1 + 1 ≤ k - 0 := by omega
        have : (m + 1 + 1 : ℝ) ≤ k := by exact_mod_cast (by omega : m + 1 + 1 ≤ k)
        push_cast; linarith
      have := hB (m + 1)
      push_cast at hj ⊢
      nlinarith
    · have e : Bf n k q (j + 1) = 0 := by unfold Bf; rw [if_neg h2]
      rw [e]
      have : (j : ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
      have := hB j
      nlinarith
  · have e : Bf n k q j = 0 := by unfold Bf; rw [if_neg h1]
    have e2 : Bf n k q (j + 1) = 0 := by unfold Bf; rw [if_neg (by omega)]
    rw [e, e2]; simp

lemma nr_cons {n t : ℕ} (x : Fin n) (u : Fin (t + 1) → Fin n) :
    (∀ s : Fin (t + 1), (Fin.cons x u : Fin (t + 2) → Fin n) s.castSucc ≠
        (Fin.cons x u : Fin (t + 2) → Fin n) s.succ) ↔
      (x ≠ u 0 ∧ ∀ s : Fin t, u s.castSucc ≠ u s.succ) := by
  rw [Fin.forall_fin_succ]
  refine and_congr (by simp) (forall_congr' fun s => ?_)
  change u s.castSucc ≠ u s.succ ↔ _
  exact Iff.rfl

lemma inner_le (n k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hkn : k < n) {t : ℕ}
    (u : Fin (t + 1) → Fin n) :
    ∑ x : Fin n, (if x ≠ u 0 then Bf n k q (insert x (Finset.univ.image u)).card else 0)
      ≤ ((k : ℝ) - 1) * Bf n k q (Finset.univ.image u).card := by
  set I := Finset.univ.image u with hI
  have h0 : u 0 ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hjn : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hj1 : 1 ≤ I.card := Finset.card_pos.2 ⟨_, h0⟩
  rw [← Finset.sum_add_sum_compl I]
  have hA : ∑ x ∈ I, (if x ≠ u 0 then Bf n k q (insert x I).card else 0)
      = ((I.card : ℝ) - 1) * Bf n k q I.card := by
    have : ∀ x ∈ I, (if x ≠ u 0 then Bf n k q (insert x I).card else 0)
        = if x ≠ u 0 then Bf n k q I.card else 0 := by
      intro x hx; rw [Finset.insert_eq_of_mem hx]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_ne' , Finset.sum_const,
      Finset.card_erase_of_mem h0, nsmul_eq_mul]
    congr 1
    rw [Nat.cast_sub hj1]; simp
  have hC : ∑ x ∈ Iᶜ, (if x ≠ u 0 then Bf n k q (insert x I).card else 0)
      = ((n : ℝ) - I.card) * Bf n k q (I.card + 1) := by
    have : ∀ x ∈ Iᶜ, (if x ≠ u 0 then Bf n k q (insert x I).card else 0)
        = Bf n k q (I.card + 1) := by
      intro x hx
      have hx' : x ∉ I := Finset.mem_compl.1 hx
      have : x ≠ u 0 := fun h => hx' (h ▸ h0)
      rw [if_pos this, Finset.card_insert_of_notMem hx']
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_compl, nsmul_eq_mul]
    simp only [Fintype.card_fin]
    rw [Nat.cast_sub hjn]
  rw [hA, hC]
  exact T_le n k q hq0 hkn _ hj1 hjn

lemma S_le (n k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hk1 : 1 ≤ k) (hkn : k < n) :
    ∀ t : ℕ, ∑ v : Fin (t + 1) → Fin n,
      (if (∀ s : Fin t, v s.castSucc ≠ v s.succ) then
        Bf n k q (Finset.univ.image v).card else 0)
      ≤ (n : ℝ) * ((k : ℝ) - 1) ^ t * Bf n k q 1 := by
  intro t
  induction t with
  | zero =>
    have : ∀ v : Fin 1 → Fin n, (Finset.univ.image v).card = 1 := by
      intro v
      rw [Finset.card_eq_one]
      exact ⟨v 0, by ext y; simp⟩
    simp [this]
  | succ t ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (t + 2) => Fin n)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    have hce : ∀ (x : Fin n) (u : Fin (t + 1) → Fin n),
        (Fin.consEquiv (fun _ : Fin (t + 2) => Fin n)) (x, u) = Fin.cons x u := fun _ _ => rfl
    simp only [hce, nr_cons, im_cons]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    calc _ ≤ ∑ u : Fin (t + 1) → Fin n, ((k : ℝ) - 1) *
          (if (∀ s : Fin t, u s.castSucc ≠ u s.succ) then
            Bf n k q (Finset.univ.image u).card else 0) := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hnr : ∀ s : Fin t, u s.castSucc ≠ u s.succ
          · have h3 : ∀ x : Fin n, (x ≠ u 0 ∧ ∀ s : Fin t, u s.castSucc ≠ u s.succ) ↔ x ≠ u 0 :=
              fun x => and_iff_left hnr
            simp only [h3, if_pos hnr]
            exact inner_le n k q hq0 hkn u
          · have h2 : ∀ x : Fin n, ¬ (x ≠ u 0 ∧ ∀ s : Fin t, u s.castSucc ≠ u s.succ) :=
              fun x h => hnr h.2
            rw [if_neg hnr]
            simp only [h2, if_false, Finset.sum_const_zero, mul_zero, le_refl]
      _ = ((k : ℝ) - 1) * ∑ u : Fin (t + 1) → Fin n,
          (if (∀ s : Fin t, u s.castSucc ≠ u s.succ) then
            Bf n k q (Finset.univ.image u).card else 0) := by rw [Finset.mul_sum]
      _ ≤ ((k : ℝ) - 1) * ((n : ℝ) * ((k : ℝ) - 1) ^ t * Bf n k q 1) :=
          mul_le_mul_of_nonneg_left ih hk0
      _ = _ := by ring

end LowImg

namespace LowImg

lemma Bf_ge (n k : ℕ) (q : ℝ) (hkn : k < n) (hq0 : 1 / ((n : ℝ) - k + 1) ≤ q) (hq1 : q ≤ 1)
    (j : ℕ) (hj : j + 1 ≤ k) : q ^ (j - 1) ≤ Bf n k q j := by
  have hpos : (0 : ℝ) < (n : ℝ) - k + 1 := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  have hq : 1 ≤ q * ((n : ℝ) - k + 1) := by
    have := (div_le_iff₀ hpos).1 hq0
    linarith
  have hqn : 0 ≤ q := le_trans (by positivity) hq0
  unfold Bf
  rw [if_pos hj]
  have h1 : 1 ≤ ∏ i ∈ Finset.Ico j (k - 1), (((n : ℝ) - i) * q) := by
    calc (1 : ℝ) = ∏ i ∈ Finset.Ico j (k - 1), (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro i hi
        have hi2 := (Finset.mem_Ico.1 hi).2
        have : (i : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : i + 1 ≤ k)
        nlinarith
  have := pow_nonneg hqn (j - 1)
  nlinarith

theorem main (n k : ℕ) (q : ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    (hq0 : 1 / ((n : ℝ) - k + 1) ≤ q) (hq1 : q ≤ 1) (w : Fin k → Bool) :
    ∑ v : Fin (k + 1) → Fin n,
      (if (∀ t : Fin k, v t.castSucc ≠ v t.succ) ∧ (Finset.univ.image v).card + 1 ≤ k then
        q ^ (Finset.univ.image (fun t : Fin k =>
          if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card else 0)
    ≤ ((k : ℝ) - 1) ^ k * (n.descFactorial (k - 1) : ℝ) * q ^ ((k : ℤ) - 2) := by
  have hqn : 0 ≤ q := le_trans (by
    have : (0 : ℝ) < (n : ℝ) - k + 1 := by
      have : (k : ℝ) < n := by exact_mod_cast hkn
      linarith
    positivity) hq0
  have hpt : ∀ v : Fin (k + 1) → Fin n,
      (if (∀ t : Fin k, v t.castSucc ≠ v t.succ) ∧ (Finset.univ.image v).card + 1 ≤ k then
        q ^ (Finset.univ.image (fun t : Fin k =>
          if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card else 0)
      ≤ (if (∀ t : Fin k, v t.castSucc ≠ v t.succ) then
        Bf n k q (Finset.univ.image v).card else 0) := by
    intro v
    by_cases hc : (∀ t : Fin k, v t.castSucc ≠ v t.succ) ∧ (Finset.univ.image v).card + 1 ≤ k
    · rw [if_pos hc, if_pos hc.1]
      have h1 := card_im_le k w v
      have h2 : q ^ (Finset.univ.image (arcsOf w v)).card ≤ q ^ ((Finset.univ.image v).card - 1) :=
        pow_le_pow_of_le_one hqn hq1 (by omega)
      have h3 := Bf_ge n k q hkn hq0 hq1 _ hc.2
      exact le_trans h2 h3
    · rw [if_neg hc]
      split_ifs
      · exact Bf_nonneg n k q hqn hkn _
      · exact le_rfl
  refine le_trans (Finset.sum_le_sum fun v _ => hpt v) ?_
  refine le_trans (S_le n k q hqn hk1 hkn k) ?_
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have : k = 1 := by omega
    subst this
    have : Bf n 1 q 1 = 0 := by unfold Bf; simp
    rw [this]; simp
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hB : Bf n (m + 2) q 1 = ∏ i ∈ Finset.Ico 1 (m + 1), (((n : ℝ) - i) * q) := by
      unfold Bf; simp
    rw [hB]
    have hd : (n.descFactorial (m + 2 - 1) : ℝ) = ∏ i ∈ Finset.range (m + 1), ((n : ℝ) - i) := by
      rw [show m + 2 - 1 = m + 1 by omega, Nat.descFactorial_eq_prod_range]
      push_cast
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have := Finset.mem_range.1 hi
      rw [Nat.cast_sub (by omega)]
    rw [hd, Finset.prod_range_succ', Finset.prod_Ico_eq_prod_range, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_range, Nat.add_sub_cancel]
    have e : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by push_cast; ring
    rw [e, zpow_natCast]
    have : ∀ i ∈ Finset.range m, ((n : ℝ) - ((1 + i : ℕ) : ℝ)) = (n : ℝ) - ((i + 1 : ℕ) : ℝ) := by
      intro i _; rw [add_comm]
    rw [Finset.prod_congr rfl this]
    simp only [Nat.cast_zero, sub_zero]
    exact le_of_eq (by push_cast; ring)

end LowImg

theorem solution (n k : ℕ) (q : ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    (hq0 : 1 / ((n : ℝ) - k + 1) ≤ q) (hq1 : q ≤ 1) (w : Fin k → Bool) :
    ∑ v : Fin (k + 1) → Fin n,
      (if (∀ t : Fin k, v t.castSucc ≠ v t.succ) ∧ (Finset.univ.image v).card + 1 ≤ k then
        q ^ (Finset.univ.image (fun t : Fin k =>
          if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card else 0)
    ≤ ((k : ℝ) - 1) ^ k * (n.descFactorial (k - 1) : ℝ) * q ^ ((k : ℤ) - 2) :=
  LowImg.main n k q hk1 hkn hq0 hq1 w
