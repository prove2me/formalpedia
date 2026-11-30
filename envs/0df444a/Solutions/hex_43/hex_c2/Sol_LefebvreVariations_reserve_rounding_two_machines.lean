-- Prove2me | solution 1 for LefebvreVariations.reserve_rounding_two_machines
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:25:47.752924+00:00
-- url     : https://prove2.me/submissions/026b8db5-24ee-4a2c-ad7f-96bb2a004a42

import Mathlib

set_option autoImplicit false

namespace RRW

variable {n : ℕ}

noncomputable def frac (t : Fin n → ℝ) : Finset (Fin n) := Finset.univ.filter (fun j => 0 < t j ∧ t j < 1)

/-- one rounding move along a direction supported on two fractional coordinates -/
lemma move (a b t d : Fin n → ℝ) (ht : ∀ c, 0 ≤ t c ∧ t c ≤ 1) (j k : Fin n)
    (hj : j ∈ frac t) (hk : k ∈ frac t) (hsupp : ∀ c, c ≠ j → c ≠ k → d c = 0)
    (hne : d j ≠ 0 ∨ d k ≠ 0) (ha : ∑ c, a c * d c ≤ 0) (hb : ∑ c, b c * d c = 0) :
    ∃ t' : Fin n → ℝ, (∀ c, 0 ≤ t' c ∧ t' c ≤ 1) ∧ (∀ c, 0 < t' c → 0 < t c) ∧
      (∀ c, t' c < 1 → t c < 1) ∧ ∑ c, a c * t' c ≤ ∑ c, a c * t c ∧
      ∑ c, b c * t' c = ∑ c, b c * t c ∧ (frac t').card < (frac t).card := by
  classical
  simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
  -- step length to the boundary for one coordinate
  let r : Fin n → ℝ := fun c => if 0 < d c then (1 - t c) / d c else t c / (-d c)
  let S : Finset (Fin n) := ({j, k} : Finset (Fin n)).filter (fun c => d c ≠ 0)
  have hSne : S.Nonempty := by
    rcases hne with h | h
    · exact ⟨j, by simp [S, h]⟩
    · exact ⟨k, by simp [S, h]⟩
  have hSfrac : ∀ c ∈ S, 0 < t c ∧ t c < 1 := by
    intro c hc
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc.1 with rfl | rfl
    · exact hj
    · exact hk
  have hrpos : ∀ c ∈ S, 0 < r c := by
    intro c hc
    have hf := hSfrac c hc
    have hd : d c ≠ 0 := (Finset.mem_filter.mp hc).2
    simp only [r]
    split_ifs with h
    · exact div_pos (by linarith) h
    · exact div_pos hf.1 (by
        have : d c < 0 := lt_of_le_of_ne (not_lt.mp h) hd
        linarith)
  obtain ⟨cs, hcsS, hcsmin⟩ := S.exists_min_image r hSne
  set lam := r cs with hlam
  have hlam0 : 0 < lam := hrpos cs hcsS
  have hlam_le : ∀ c ∈ S, lam ≤ r c := fun c hc => hcsmin c hc
  refine ⟨fun c => t c + lam * d c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : c ∈ S
    · have hd : d c ≠ 0 := (Finset.mem_filter.mp hc).2
      have hl := hlam_le c hc
      have htc := ht c
      simp only [r] at hl
      split_ifs at hl with h
      · rw [le_div_iff₀ h] at hl
        constructor <;> nlinarith
      · have hneg : d c < 0 := lt_of_le_of_ne (not_lt.mp h) hd
        rw [le_div_iff₀ (by linarith)] at hl
        constructor <;> nlinarith
    · have hd : d c = 0 := by
        by_contra hd
        apply hc
        simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, hd⟩
        by_contra hjk
        push_neg at hjk
        exact hd (hsupp c hjk.1 hjk.2)
      simp only [hd, mul_zero, add_zero]; exact ht c
  · intro c hc
    by_cases h1 : c = j
    · subst h1; exact hj.1
    by_cases h2 : c = k
    · subst h2; exact hk.1
    simpa [hsupp c h1 h2] using hc
  · intro c hc
    by_cases h1 : c = j
    · subst h1; exact hj.2
    by_cases h2 : c = k
    · subst h2; exact hk.2
    simpa [hsupp c h1 h2] using hc
  · have : ∑ c, a c * (t c + lam * d c) = ∑ c, a c * t c + lam * ∑ c, a c * d c := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun c _ => by ring)
    rw [this]; nlinarith
  · have : ∑ c, b c * (t c + lam * d c) = ∑ c, b c * t c + lam * ∑ c, b c * d c := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun c _ => by ring)
    rw [this, hb, mul_zero, add_zero]
  · -- the minimizing coordinate leaves the fractional set
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨cs, ?_, ?_⟩
      · simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and]; exact hSfrac cs hcsS
      · simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt]
        have hd : d cs ≠ 0 := (Finset.mem_filter.mp hcsS).2
        simp only [hlam, r]
        split_ifs with h
        · right; rw [div_mul_cancel₀ _ (ne_of_gt h)]; linarith
        · left
          rw [div_mul_eq_mul_div]
          have : t cs * d cs / -d cs = - t cs := by field_simp
          linarith
    · intro c hc
      simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      by_cases h1 : c = j
      · subst h1; exact hj
      by_cases h2 : c = k
      · subst h2; exact hk
      simpa [hsupp c h1 h2] using hc

/-- a direction supported on `{j, k}` keeping the `b`-load and not increasing the `a`-load -/
lemma direction (a b : Fin n → ℝ) (j k : Fin n) (hjk : j ≠ k) :
    ∃ d : Fin n → ℝ, (∀ c, c ≠ j → c ≠ k → d c = 0) ∧ (d j ≠ 0 ∨ d k ≠ 0) ∧
      ∑ c, a c * d c ≤ 0 ∧ ∑ c, b c * d c = 0 := by
  classical
  have key : ∀ x y : ℝ, ∑ c, a c * (Pi.single j x + Pi.single k y : Fin n → ℝ) c = a j * x + a k * y ∧
      ∑ c, b c * (Pi.single j x + Pi.single k y : Fin n → ℝ) c = b j * x + b k * y := by
    intro x y
    constructor <;>
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j (fun c _ hc => by simp [Pi.single_apply, hc]) (by simp),
        Finset.sum_eq_single k (fun c _ hc => by simp [Pi.single_apply, hc]) (by simp)]
      simp
  have hval : ∀ x y : ℝ, (Pi.single j x + Pi.single k y : Fin n → ℝ) j = x ∧
      (Pi.single j x + Pi.single k y : Fin n → ℝ) k = y := by
    intro x y
    simp [Pi.single_apply, hjk, hjk.symm]
  have hsupp : ∀ x y : ℝ, ∀ c, c ≠ j → c ≠ k → (Pi.single j x + Pi.single k y : Fin n → ℝ) c = 0 := by
    intro x y c h1 h2; simp [Pi.single_apply, h1, h2]
  -- choose (x, y)
  by_cases hb0 : b j = 0 ∧ b k = 0
  · by_cases ha0 : a j = 0 ∧ a k = 0
    · refine ⟨Pi.single j 1 + Pi.single k (-1), hsupp _ _, Or.inl (by rw [(hval _ _).1]; norm_num), ?_, ?_⟩
      · rw [(key _ _).1, ha0.1, ha0.2]; norm_num
      · rw [(key _ _).2, hb0.1, hb0.2]; norm_num
    · refine ⟨Pi.single j (a k) + Pi.single k (-a j), hsupp _ _, ?_, ?_, ?_⟩
      · rw [(hval _ _).1, (hval _ _).2]
        by_contra h; push_neg at h
        exact ha0 ⟨by linarith [h.2], h.1⟩
      · rw [(key _ _).1]; nlinarith
      · rw [(key _ _).2, hb0.1, hb0.2]; norm_num
  · rcases le_total (a j * b k - a k * b j) 0 with hs | hs
    · refine ⟨Pi.single j (b k) + Pi.single k (-b j), hsupp _ _, ?_, ?_, ?_⟩
      · rw [(hval _ _).1, (hval _ _).2]
        by_contra h; push_neg at h
        exact hb0 ⟨by linarith [h.2], h.1⟩
      · rw [(key _ _).1]; nlinarith
      · rw [(key _ _).2]; ring
    · refine ⟨Pi.single j (-b k) + Pi.single k (b j), hsupp _ _, ?_, ?_, ?_⟩
      · rw [(hval _ _).1, (hval _ _).2]
        by_contra h; push_neg at h
        exact hb0 ⟨h.2, by linarith [h.1]⟩
      · rw [(key _ _).1]; nlinarith
      · rw [(key _ _).2]; ring

lemma round (a b : Fin n → ℝ) : ∀ N : ℕ, ∀ t : Fin n → ℝ, (frac t).card = N → (∀ c, 0 ≤ t c ∧ t c ≤ 1) →
    ∃ s : Fin n → ℝ, (∀ c, 0 ≤ s c ∧ s c ≤ 1) ∧ (∀ c, 0 < s c → 0 < t c) ∧
      (∀ c, s c < 1 → t c < 1) ∧ ∑ c, a c * s c ≤ ∑ c, a c * t c ∧
      ∑ c, b c * s c = ∑ c, b c * t c ∧ (frac s).card ≤ 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro t hN ht
    by_cases h1 : (frac t).card ≤ 1
    · exact ⟨t, ht, fun c h => h, fun c h => h, le_rfl, rfl, h1⟩
    · push_neg at h1
      obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp h1
      obtain ⟨d, hsupp, hne, ha, hb⟩ := direction a b j k hjk
      obtain ⟨t', ht', hp, hq, hsa, hsb, hlt⟩ := move a b t d ht j k hj hk hsupp hne ha hb
      obtain ⟨s, hs, hp', hq', hsa', hsb', hs1⟩ := ih _ (hN ▸ hlt) t' rfl ht'
      exact ⟨s, hs, fun c h => hp c (hp' c h), fun c h => hq c (hq' c h), hsa'.trans hsa,
        hsb'.trans hsb, hs1⟩

end RRW

open RRW in
theorem solution {n : ℕ} (p : Fin 2 → Fin n → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (y : Fin 2 → Fin n → ℝ) (hy : ∀ i j, 0 ≤ y i j) (hsum : ∀ j, ∑ i, y i j = 1) :
    ∃ π : Fin n → Fin 2, (∀ j, 0 < y (π j) j) ∧
      ∀ i, ∑ j ∈ Finset.univ.filter (fun j => π j = i), p i j ≤
        ∑ j, p i j * y i j + ⨆ j : {j : Fin n // 0 < y i j}, p i j.val := by
  classical
  have hy1 : ∀ j, y 1 j = 1 - y 0 j := fun j => by
    have := hsum j; rw [Fin.sum_univ_two] at this; linarith
  have ht : ∀ c, 0 ≤ y 0 c ∧ y 0 c ≤ 1 := fun c => ⟨hy 0 c, by linarith [hy 1 c, hy1 c]⟩
  obtain ⟨s, hs, hpos, hlt1, hsa, hsb, hs1⟩ := round (p 0) (p 1) _ (y 0) rfl ht
  let π : Fin n → Fin 2 := fun j => if s j = 0 then 1 else 0
  have hM : ∀ i, ∀ j, 0 < y i j → p i j ≤ ⨆ j : {j : Fin n // 0 < y i j}, p i j.val := by
    intro i j hj
    exact le_ciSup (f := fun j : {j : Fin n // 0 < y i j} => p i j.val) (Set.finite_range _).bddAbove ⟨j, hj⟩
  have hM0 : ∀ i, 0 ≤ ⨆ j : {j : Fin n // 0 < y i j}, p i j.val := fun i =>
    Real.iSup_nonneg (fun j => hp i j.val)
  refine ⟨π, ?_, ?_⟩
  · intro j
    simp only [π]
    split_ifs with h
    · rw [hy1]; have := hlt1 j (by rw [h]; norm_num); linarith
    · exact hpos j (lt_of_le_of_ne (hs j).1 (Ne.symm h))
  · intro i
    rw [Finset.sum_filter]
    fin_cases i
    · -- machine 0: integral jobs plus at most one fractional job
      simp only [Fin.zero_eta, Fin.isValue]
      have hpt : ∀ j, (if π j = 0 then p 0 j else 0) ≤ p 0 j * s j +
          (if j ∈ frac s then p 0 j else 0) := by
        intro j
        simp only [π, frac, Finset.mem_filter, Finset.mem_univ, true_and]
        have h0 := hp 0 j
        have hsj := hs j
        by_cases hz : s j = 0
        · simp [hz]
        · simp only [hz, if_false, if_true]
          by_cases hone : s j = 1
          · rw [hone]; simp
          · have : 0 < s j ∧ s j < 1 := ⟨lt_of_le_of_ne hsj.1 (Ne.symm hz), lt_of_le_of_ne hsj.2 hone⟩
            rw [if_pos this]; nlinarith
      have hextra : ∑ j, (if j ∈ frac s then p 0 j else 0) ≤ ⨆ j : {j : Fin n // 0 < y 0 j}, p 0 j.val := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with h0 | h1
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; exact hM0 0
        · obtain ⟨f, hf⟩ := Finset.card_eq_one.mp h1
          rw [hf, Finset.sum_singleton]
          have : f ∈ frac s := by rw [hf]; simp
          simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact hM 0 f (hpos f this.1)
      calc ∑ j, (if π j = 0 then p 0 j else 0)
          ≤ ∑ j, (p 0 j * s j + (if j ∈ frac s then p 0 j else 0)) := Finset.sum_le_sum (fun j _ => hpt j)
        _ = ∑ j, p 0 j * s j + ∑ j, (if j ∈ frac s then p 0 j else 0) := Finset.sum_add_distrib
        _ ≤ ∑ j, p 0 j * y 0 j + ⨆ j : {j : Fin n // 0 < y 0 j}, p 0 j.val := add_le_add hsa hextra
    · -- machine 1: only jobs with s = 0
      simp only [Fin.mk_one, Fin.isValue]
      have hpt : ∀ j, (if π j = 1 then p 1 j else 0) ≤ p 1 j * (1 - s j) := by
        intro j
        simp only [π]
        have h1 := hp 1 j
        have hsj := hs j
        by_cases hz : s j = 0
        · simp [hz]
        · simp only [hz, if_false]
          rw [if_neg (by decide)]
          nlinarith
      have hsb' : ∑ j, p 1 j * (1 - s j) = ∑ j, p 1 j * y 1 j := by
        simp only [hy1, mul_sub, mul_one, Finset.sum_sub_distrib, hsb]
      calc ∑ j, (if π j = 1 then p 1 j else 0) ≤ ∑ j, p 1 j * (1 - s j) := Finset.sum_le_sum (fun j _ => hpt j)
        _ = ∑ j, p 1 j * y 1 j := hsb'
        _ ≤ ∑ j, p 1 j * y 1 j + ⨆ j : {j : Fin n // 0 < y 1 j}, p 1 j.val := le_add_of_nonneg_right (hM0 1)
