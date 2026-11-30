-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:07:44.01568+00:00
-- url     : https://prove2.me/submissions/153fac79-d41f-4127-a104-30117a88c0cb

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws
import Theorems.hex_a3.hex_f1.Thm_RecoveryStorage3SUM_Adaptive_lemma_2_2
import Theorems.hex_fb.hex_a8.Thm_RecoveryStorage3SUM_Adaptive_pass_rate

set_option autoImplicit false

namespace RS3_T46
open RecoveryStorage3SUM.Adaptive

lemma unifProb_mono {α : Type*} (S : Finset α) (E F : α → Prop) (h : ∀ x ∈ S, E x → F x) :
    unifProb S E ≤ unifProb S F := by
  classical
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.1 hx.2⟩)

lemma markov {α : Type*} (S : Finset α) (f : α → ℝ) (t : ℝ) (ht : 0 < t)
    (hf : ∀ x, 0 ≤ f x) :
    unifProb S (fun x => t < f x) ≤ (∑ x ∈ S, f x) / (t * S.card) := by
  classical
  unfold unifProb
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · simp [h0]
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hpos
  rw [div_le_div_iff₀ hS (by positivity)]
  have h1 : t * ((S.filter fun x => t < f x).card : ℝ) ≤ ∑ x ∈ S, f x := by
    calc t * ((S.filter fun x => t < f x).card : ℝ)
        = ∑ x ∈ S.filter (fun x => t < f x), t := by rw [Finset.sum_const]; ring
      _ ≤ ∑ x ∈ S.filter (fun x => t < f x), f x :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2.le
      _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => hf x)
  calc ((S.filter fun x => t < f x).card : ℝ) * (t * S.card)
      = (t * ((S.filter fun x => t < f x).card : ℝ)) * S.card := by ring
    _ ≤ (∑ x ∈ S, f x) * S.card := by gcongr

/-- residue equality gives divisibility. -/
lemma dvd_of_residue_eq (p : ℕ) (hp : 0 < p) (u v : ℤ) (h : residue p u = residue p v) :
    (p : ℤ) ∣ u - v := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  unfold residue at h
  have h1 : 0 ≤ u % (p : ℤ) := Int.emod_nonneg _ hp'.ne'
  have h2 : 0 ≤ v % (p : ℤ) := Int.emod_nonneg _ hp'.ne'
  have h3 : u % (p : ℤ) = v % (p : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    simpa only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] using this
  have : v ≡ u [ZMOD p] := h3.symm
  exact this.dvd

/-- The "other sums" part `S₂(p)`. -/
def S2 (A B : Finset ℤ) (c : ℤ) (p : ℕ) : Finset (ℤ × ℤ) :=
  ((A ×ˢ B).filter fun x => x.1 + x.2 ≠ c).filter fun x => (p : ℤ) ∣ x.1 + x.2 - c

lemma card_M_le (A B R : Finset ℤ) (δ : ℝ) (c : ℤ) (p : ℕ) (hp : 0 < p)
    (hcov : HeavyCovered A B R δ) :
    ((unmarkedClass A B R p (residue p c)).card : ℝ) ≤
      heavyThreshold A.card δ + ((S2 A B c p).card : ℝ) := by
  classical
  set S1 := (A ×ˢ B).filter fun x => x.1 + x.2 = c ∧ x.1 + x.2 ∉ markedSet R B with hS1
  have hsub : unmarkedClass A B R p (residue p c) ⊆ S1 ∪ S2 A B c p := by
    intro x hx
    simp only [unmarkedClass, Finset.mem_filter] at hx
    by_cases hxc : x.1 + x.2 = c
    · exact Finset.mem_union_left _ (by simp only [hS1, Finset.mem_filter]; exact ⟨hx.1, hxc, hx.2.2⟩)
    · apply Finset.mem_union_right
      simp only [S2, Finset.mem_filter]
      exact ⟨⟨hx.1, hxc⟩, dvd_of_residue_eq p hp _ _ hx.2.1⟩
  have hτ : 0 ≤ heavyThreshold A.card δ := by
    unfold heavyThreshold
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  have hS1 : (S1.card : ℝ) ≤ heavyThreshold A.card δ := by
    rcases S1.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h, hτ]
    · have hx' := hx
      simp only [hS1, Finset.mem_filter] at hx'
      obtain ⟨hxAB, hxc, hxm⟩ := hx'
      have hle : S1.card ≤ countIn A B c := by
        unfold countIn
        exact Finset.card_le_card (fun y hy => by
          simp only [hS1, Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1⟩)
      have hpos : 0 < countIn A B c := lt_of_lt_of_le (Finset.card_pos.2 ⟨x, hx⟩) hle
      have hnh : ¬ IsHeavy A B δ c := fun hh => by
        have := hcov c hh
        rw [← hxc] at this
        exact hxm this
      have hlt : (countIn A B c : ℝ) < heavyThreshold A.card δ := by
        by_contra hge
        exact hnh ⟨hpos, le_of_not_gt hge⟩
      have : (S1.card : ℝ) ≤ countIn A B c := by exact_mod_cast hle
      linarith
  calc ((unmarkedClass A B R p (residue p c)).card : ℝ) ≤ ((S1 ∪ S2 A B c p).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (S1.card : ℝ) + (S2 A B c p).card := by exact_mod_cast Finset.card_union_le _ _
    _ ≤ _ := by linarith

/-- Double counting: `∑_p |S₂(p)| = ∑_x #{p : p ∣ sum - c}`. -/
lemma sum_S2 (A B : Finset ℤ) (c : ℤ) (PS : Finset ℕ) :
    ∑ p ∈ PS, ((S2 A B c p).card : ℝ) =
      ∑ x ∈ (A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c),
        ((PS.filter fun p : ℕ => (p : ℤ) ∣ x.1 + x.2 - c).card : ℝ) := by
  classical
  simp only [S2, Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]

lemma card_filter_le_of_unifProb {α : Type*} (S : Finset α) (E : α → Prop) [DecidablePred E]
    (b : ℝ) (hb : unifProb S E ≤ b) (hb0 : 0 ≤ b) :
    ((S.filter E).card : ℝ) ≤ b * S.card := by
  classical
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0]; simp
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hpos
  unfold unifProb at hb
  rw [div_le_iff₀ hS] at hb
  refine le_of_eq_of_le ?_ hb
  congr 2
  ext x; simp

lemma fresh_bound (A B R : Finset ℤ) (δ : ℝ) (c : ℤ) (PS : Finset ℕ) (hcov : HeavyCovered A B R δ)
    (b : ℝ) (hb0 : 0 ≤ b) (hτ : 0 < heavyThreshold A.card δ)
    (hdiv : ∀ x ∈ A ×ˢ B, x.1 + x.2 ≠ c →
      unifProb PS (fun p : ℕ => (p : ℤ) ∣ x.1 + x.2 - c) ≤ b)
    (hPS : ∀ p ∈ PS, 0 < p) :
    unifProb PS (fun p => 2 * heavyThreshold A.card δ <
        ((unmarkedClass A B R p (residue p c)).card : ℝ)) ≤
      (A.card * B.card : ℝ) * b / heavyThreshold A.card δ := by
  classical
  set τ := heavyThreshold A.card δ with hτdef
  calc unifProb PS (fun p => 2 * τ < ((unmarkedClass A B R p (residue p c)).card : ℝ))
      ≤ unifProb PS (fun p => τ < ((S2 A B c p).card : ℝ)) := by
        apply unifProb_mono
        intro p hp h
        have := card_M_le A B R δ c p (hPS p hp) hcov
        linarith
    _ ≤ (∑ p ∈ PS, ((S2 A B c p).card : ℝ)) / (τ * PS.card) :=
        markov PS _ τ hτ (fun _ => Nat.cast_nonneg _)
    _ ≤ (A.card * B.card : ℝ) * b / τ := by
        rcases Nat.eq_zero_or_pos PS.card with h0 | hpos
        · rw [h0]; simp only [Nat.cast_zero, mul_zero, div_zero]
          exact div_nonneg (mul_nonneg (by positivity) hb0) hτ.le
        have hS : (0 : ℝ) < PS.card := by exact_mod_cast hpos
        rw [sum_S2, div_le_div_iff₀ (by positivity) hτ]
        have hsum : ∑ x ∈ (A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c),
            ((PS.filter fun p : ℕ => (p : ℤ) ∣ x.1 + x.2 - c).card : ℝ) ≤
            ((A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c)).card * (b * PS.card) := by
          calc _ ≤ ∑ x ∈ (A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c), (b * PS.card) := by
                apply Finset.sum_le_sum
                intro x hx
                simp only [Finset.mem_filter] at hx
                exact card_filter_le_of_unifProb _ _ b (hdiv x hx.1 hx.2) hb0
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (((A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c)).card : ℝ) ≤ A.card * B.card := by
          have := Finset.card_le_card (Finset.filter_subset (fun x : ℤ × ℤ => x.1 + x.2 ≠ c) (A ×ˢ B))
          rw [Finset.card_product] at this
          exact_mod_cast this
        calc (∑ x ∈ (A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c),
              ((PS.filter fun p : ℕ => (p : ℤ) ∣ x.1 + x.2 - c).card : ℝ)) * τ
            ≤ (((A ×ˢ B).filter (fun x => x.1 + x.2 ≠ c)).card * (b * PS.card)) * τ := by
              gcongr
          _ ≤ ((A.card * B.card : ℝ) * (b * PS.card)) * τ := by gcongr
          _ = (A.card * B.card : ℝ) * b * (τ * PS.card) := by ring

/-- Transfer from fresh primes to accepted attempts. -/
lemma passing_transfer (A B R : Finset ℤ) (δ : ℝ) (K L : ℕ) (E : ℕ → Prop)
    (hne : (passingAttempts A B R δ K L).Nonempty)
    (hrate : ((attemptSpace A δ K L).card : ℝ) ≤ 2 * ((passingAttempts A B R δ K L).card : ℝ)) :
    unifProb (passingAttempts A B R δ K L) (fun x => E x.1) ≤
      2 * unifProb (primeSpace A.card δ) E := by
  classical
  unfold unifProb
  have hP : (0 : ℝ) < (passingAttempts A B R δ K L).card := by exact_mod_cast hne.card_pos
  have hsub : (passingAttempts A B R δ K L).filter (fun x => E x.1) ⊆
      (primeSpace A.card δ).filter E ×ˢ partitionsSpace A K L := by
    intro x hx
    simp only [passingAttempts, attemptSpace, Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hx.1.1.1, hx.2⟩, hx.1.1.2⟩
  have hcardA : ((attemptSpace A δ K L).card : ℝ) =
      (primeSpace A.card δ).card * (partitionsSpace A K L).card := by
    unfold attemptSpace; rw [Finset.card_product]; push_cast; ring
  have h1 : (((passingAttempts A B R δ K L).filter (fun x => E x.1)).card : ℝ) ≤
      ((primeSpace A.card δ).filter E).card * (partitionsSpace A K L).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_product] at this
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (primeSpace A.card δ).card with h0 | hpos
  · exfalso
    have : ((attemptSpace A δ K L).card : ℝ) = 0 := by rw [hcardA, h0]; simp
    have h2 : (passingAttempts A B R δ K L).card ≤ (attemptSpace A δ K L).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have : ((passingAttempts A B R δ K L).card : ℝ) ≤ 0 := by
      calc ((passingAttempts A B R δ K L).card : ℝ) ≤ (attemptSpace A δ K L).card := by
            exact_mod_cast h2
        _ = 0 := this
    linarith
  have hPS : (0 : ℝ) < (primeSpace A.card δ).card := by exact_mod_cast hpos
  rw [div_le_iff₀ hP]
  have hQ : (0 : ℝ) ≤ (partitionsSpace A K L).card := Nat.cast_nonneg _
  calc (((passingAttempts A B R δ K L).filter (fun x => E x.1)).card : ℝ)
      ≤ ((primeSpace A.card δ).filter E).card * (partitionsSpace A K L).card := h1
    _ = (((primeSpace A.card δ).filter E).card / (primeSpace A.card δ).card) *
          ((primeSpace A.card δ).card * (partitionsSpace A K L).card) := by
        field_simp
    _ ≤ (((primeSpace A.card δ).filter E).card / (primeSpace A.card δ).card) *
          (2 * ((passingAttempts A B R δ K L).card : ℝ)) := by
        rw [← hcardA]; gcongr
    _ = 2 * (((primeSpace A.card δ).filter E).card / (primeSpace A.card δ).card) *
          (passingAttempts A B R δ K L).card := by ring

lemma primeSpace_eq (n : ℕ) (δ : ℝ) (hP : 2 ≤ primeLow n δ) :
    primeSpace n δ = (Finset.Icc ⌈(primeLow n δ : ℝ)⌉₊ ⌊2 * (primeLow n δ : ℝ)⌋₊).filter Nat.Prime := by
  have h1 : ⌈(primeLow n δ : ℝ)⌉₊ = primeLow n δ := Nat.ceil_natCast _
  have h2 : ⌊2 * (primeLow n δ : ℝ)⌋₊ = 2 * primeLow n δ := by
    rw [show (2 : ℝ) * (primeLow n δ : ℝ) = ((2 * primeLow n δ : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  rw [h1, h2]
  unfold primeSpace
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.le⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3⟩
    rintro rfl
    exact Nat.not_prime_mul (by norm_num) (by omega) h3

lemma analysis (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (C₂ : ℝ) (hC₂ : 0 < C₂) :
    (n : ℝ) * n * (C₂ * Real.log ((n : ℝ) + 2) / (primeLow n δ : ℝ)) / heavyThreshold n δ ≤
      2 * C₂ / Real.log n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  set a := (n : ℝ) ^ (2 - δ) with ha
  set b := (n : ℝ) ^ δ with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hn0 _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hn0 _
  have hab : a * b = (n : ℝ) * n := by
    rw [ha, hb, ← Real.rpow_add hn0]
    norm_num
    first | ring | (rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring)
  have hP : a * L ^ 3 ≤ (primeLow n δ : ℝ) := Nat.le_ceil _
  have hlog2 : Real.log ((n : ℝ) + 2) ≤ 2 * L := by
    have : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) this
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  have hτ : heavyThreshold n δ = b * L ^ 2 := rfl
  rw [hτ]
  have hPpos : 0 < (primeLow n δ : ℝ) := lt_of_lt_of_le (by positivity) hP
  have hlogpos : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  calc (n : ℝ) * n * (C₂ * Real.log ((n : ℝ) + 2) / (primeLow n δ : ℝ)) / (b * L ^ 2)
      ≤ (n : ℝ) * n * (C₂ * (2 * L) / (a * L ^ 3)) / (b * L ^ 2) := by
        gcongr
    _ = 2 * C₂ / L ^ 4 := by
        rw [← hab]; field_simp
    _ ≤ 2 * C₂ / L := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)

lemma primeLow_bounds (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (H κ : ℕ) :
    (2 : ℝ) ≤ (primeLow n δ : ℝ) ∧
      (primeLow n δ : ℝ) ≤ ((2 * H + 2 : ℕ) : ℝ) * ((n : ℝ) + 2) ^ (κ + 5) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  have hLn : L ≤ n := Real.log_le_self hn0.le
  have hlo : (n : ℝ) ≤ (n : ℝ) ^ (2 - δ) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hhi : (n : ℝ) ^ (2 - δ) ≤ (n : ℝ) ^ 2 := by
    calc (n : ℝ) ^ (2 - δ) ≤ (n : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = (n : ℝ) ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hP1 : (n : ℝ) ^ (2 - δ) * L ^ 3 ≤ (primeLow n δ : ℝ) := Nat.le_ceil _
  have hP2 : (primeLow n δ : ℝ) < (n : ℝ) ^ (2 - δ) * L ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  constructor
  · have : (n : ℝ) ≤ (n : ℝ) ^ (2 - δ) * L ^ 3 := by
      have : 1 ≤ L ^ 3 := one_le_pow₀ hL1
      nlinarith
    linarith
  · have hL3 : L ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hLn 3
    have h5 : (n : ℝ) ^ (2 - δ) * L ^ 3 + 1 ≤ ((n : ℝ) + 2) ^ 5 := by
      have : (n : ℝ) ^ (2 - δ) * L ^ 3 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by
        apply mul_le_mul hhi hL3 (by positivity) (by positivity)
      nlinarith [pow_pos hn0 2, pow_pos hn0 3, pow_pos hn0 4]
    have h6 : ((n : ℝ) + 2) ^ 5 ≤ ((2 * H + 2 : ℕ) : ℝ) * ((n : ℝ) + 2) ^ (κ + 5) := by
      have h1 : ((n : ℝ) + 2) ^ 5 ≤ ((n : ℝ) + 2) ^ (κ + 5) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have h2 : (1 : ℝ) ≤ ((2 * H + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)]
      nlinarith [pow_pos (show (0:ℝ) < (n:ℝ) + 2 by linarith) (κ + 5)]
    linarith

lemma poly_sum (H κ n : ℕ) (u v : ℤ) (hu : PolyBounded H κ n u) (hv : PolyBounded H κ n v) :
    PolyBounded (2 * H + 2) (κ + 5) n (u + v) := by
  unfold PolyBounded at *
  have hbase : (1 : ℤ) ≤ (n : ℤ) + 2 := by omega
  have hpow : ((n : ℤ) + 2) ^ κ ≤ ((n : ℤ) + 2) ^ (κ + 5) := pow_le_pow_right₀ hbase (by omega)
  have hp0 : (0 : ℤ) ≤ ((n : ℤ) + 2) ^ κ := by positivity
  have hH : (0 : ℤ) ≤ (H : ℤ) := by positivity
  calc |u + v| ≤ |u| + |v| := abs_add_le _ _
    _ ≤ 2 * ((H : ℤ) * ((n : ℤ) + 2) ^ κ) := by linarith
    _ ≤ ((2 * H + 2 : ℕ) : ℤ) * ((n : ℤ) + 2) ^ (κ + 5) := by
        push_cast
        nlinarith

lemma poly_lift (H κ n : ℕ) (u : ℤ) (hu : PolyBounded H κ n u) :
    PolyBounded (2 * H + 2) (κ + 5) n u := by
  have := poly_sum H κ n u 0 hu (by unfold PolyBounded; simp; positivity)
  simpa using this

theorem main (H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (cK : ℕ) (hcK : 1 ≤ cK) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ), n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      unifProb (primeSpace A.card δ)
          (fun p => 2 * heavyThreshold A.card δ <
            ((unmarkedClass A B R p (residue p c)).card : ℝ)) ≤ C / Real.log A.card ∧
      unifProb (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ))
          (fun x => 2 * heavyThreshold A.card δ <
            ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ)) ≤ C / Real.log A.card := by
  obtain ⟨C₂, hC₂, h22⟩ := lemma_2_2 (2 * H + 2) (κ + 5)
  obtain ⟨n₁, hpass⟩ := pass_rate H κ δ hδ₀ hδ₁ cK hcK
  refine ⟨4 * C₂, max n₁ 3, by positivity, ?_⟩
  intro A B R c hn hBA hA hB hc hR hcov
  have hn3 : 3 ≤ A.card := le_trans (le_max_right _ _) hn
  have hn1 : n₁ ≤ A.card := le_trans (le_max_left _ _) hn
  obtain ⟨hne, hrate⟩ := hpass A B R hn1 hBA hA hB hR hcov
  have hn' : (3 : ℝ) ≤ A.card := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < A.card := by linarith
  have hLpos : 0 < Real.log A.card := Real.log_pos (by linarith)
  have hτ : 0 < heavyThreshold A.card δ := by
    unfold heavyThreshold
    exact mul_pos (Real.rpow_pos_of_pos hn0 _) (pow_pos hLpos 2)
  obtain ⟨hR2, hRle⟩ := primeLow_bounds A.card hn3 δ hδ₀ hδ₁ H κ
  have hP2 : 2 ≤ primeLow A.card δ := by exact_mod_cast hR2
  set b := C₂ * Real.log ((A.card : ℝ) + 2) / (primeLow A.card δ : ℝ) with hbdef
  have hb0 : 0 ≤ b := by
    apply div_nonneg (mul_nonneg hC₂.le (Real.log_nonneg (by linarith))) (Nat.cast_nonneg _)
  have hdiv : ∀ x ∈ A ×ˢ B, x.1 + x.2 ≠ c →
      unifProb (primeSpace A.card δ) (fun p : ℕ => (p : ℤ) ∣ x.1 + x.2 - c) ≤ b := by
    intro x hx hne'
    rw [Finset.mem_product] at hx
    rw [primeSpace_eq A.card δ hP2]
    exact h22 A.card (primeLow A.card δ) (x.1 + x.2) c hne'
      (poly_sum H κ A.card _ _ (hA _ hx.1) (hB _ hx.2)) (poly_lift H κ A.card c hc) hR2 hRle
  have hPS : ∀ p ∈ primeSpace A.card δ, 0 < p := by
    intro p hp
    unfold primeSpace at hp
    exact (Finset.mem_filter.1 hp).2.pos
  have hfresh := fresh_bound A B R δ c (primeSpace A.card δ) hcov b hb0 hτ hdiv hPS
  rw [hBA] at hfresh
  have han := analysis A.card hn3 δ hδ₀ hδ₁ C₂ hC₂
  have h1 : unifProb (primeSpace A.card δ)
      (fun p => 2 * heavyThreshold A.card δ <
        ((unmarkedClass A B R p (residue p c)).card : ℝ)) ≤ 2 * C₂ / Real.log A.card :=
    le_trans hfresh han
  refine ⟨le_trans h1 ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ hLpos.le; linarith
  · have h2 := passing_transfer A B R δ (logCount cK A.card) (numParts A.card δ)
      (fun p => 2 * heavyThreshold A.card δ < ((unmarkedClass A B R p (residue p c)).card : ℝ))
      hne hrate
    refine le_trans h2 ?_
    calc 2 * unifProb (primeSpace A.card δ) (fun p => 2 * heavyThreshold A.card δ <
            ((unmarkedClass A B R p (residue p c)).card : ℝ))
        ≤ 2 * (2 * C₂ / Real.log A.card) := by linarith
      _ = 4 * C₂ / Real.log A.card := by ring

end RS3_T46

open RecoveryStorage3SUM.Adaptive in
theorem solution (H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (cK : ℕ) (hcK : 1 ≤ cK) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (A B R : Finset ℤ) (c : ℤ), n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      PolyBounded H κ A.card c → R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      unifProb (primeSpace A.card δ)
          (fun p => 2 * heavyThreshold A.card δ <
            ((unmarkedClass A B R p (residue p c)).card : ℝ)) ≤ C / Real.log A.card ∧
      unifProb (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ))
          (fun x => 2 * heavyThreshold A.card δ <
            ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ)) ≤ C / Real.log A.card :=
  RS3_T46.main H κ δ hδ₀ hδ₁ cK hcK
