-- Prove2me | solution 1 for AHU.FFT.theorem_7_5
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:58:14.455+00:00
-- url     : https://prove2.me/submissions/5a79a3b4-3b50-4eac-a51b-f3c532deeb81

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot

set_option autoImplicit false

namespace AHU.FFT

theorem theorem_7_5 (n ω : ℕ) (hn : ∃ e : ℕ, 1 ≤ e ∧ n = 2 ^ e) (hω : ∃ f : ℕ, 1 ≤ f ∧ ω = 2 ^ f) :
    IsUnit (n : ZMod (ω ^ (n / 2) + 1)) ∧
      IsPrincipalRoot (ω : ZMod (ω ^ (n / 2) + 1)) n := by
  obtain ⟨e, he, rfl⟩ := hn
  obtain ⟨f, hf, rfl⟩ := hω
  have hdiv : 2 ^ e / 2 = 2 ^ (e - 1) := by
    rcases e with _ | e'
    · omega
    · simp [pow_succ]
  set t : ℕ := f * 2 ^ (e - 1) with ht
  set m : ℕ := 2 ^ t + 1 with hm
  have hpos_t : 0 < t := by rw [ht]; positivity
  have hm_eq : (2 ^ f) ^ (2 ^ e / 2) + 1 = m := by rw [hm, ht, hdiv, ← pow_mul]
  rw [hm_eq]
  have key : (2 : ZMod m) ^ t = -1 := by
    have h : ((2 ^ t + 1 : ℕ) : ZMod m) = 0 := ZMod.natCast_self _
    have h2 : ((2 ^ t : ℕ) : ZMod m) + 1 = 0 := by push_cast; push_cast at h; exact h
    have h3 : ((2 ^ t : ℕ) : ZMod m) = -1 := eq_neg_of_add_eq_zero_left h2
    rw [← h3]; push_cast; rfl
  have hm_ge : 3 ≤ m := by
    rw [hm]
    have h2le : 2 ≤ 2 ^ t := by
      calc (2:ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hpos_t
    omega
  have hneg1ne : (-1 : ZMod m) ≠ 1 := by
    intro hcontra
    have h2eq : ((2 : ℕ) : ZMod m) = 0 := by
      have hh : (-1 : ZMod m) + 1 = 1 + 1 := by rw [hcontra]
      simp only [neg_add_cancel, one_add_one_eq_two] at hh
      exact hh.symm
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2eq
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  set a : ZMod m := ((2 ^ f : ℕ) : ZMod m) with ha
  have ha_eq : a = (2 : ZMod m) ^ f := by rw [ha]; push_cast; rfl
  have hcop2m : Nat.Coprime 2 m := by
    rw [hm, Nat.coprime_two_left]
    rcases t with _ | t'
    · omega
    · exact ⟨2 ^ t', by rw [pow_succ]; ring⟩
  have ha_unit : IsUnit a := by
    have hcop : Nat.Coprime (2 ^ f) m := hcop2m.pow_left f
    have h := (ZMod.isUnit_iff_coprime (2 ^ f) m).mpr hcop
    exact ha ▸ h
  have hf_half : a ^ (2 ^ (e - 1)) = -1 := by
    rw [ha_eq, ← pow_mul, ← ht, pow_mul] at *
    exact key
  have hf_full : a ^ (2 ^ e) = 1 := by
    have hsucc : 2 ^ e = 2 ^ (e - 1) + 2 ^ (e - 1) := by
      rcases e with _ | e'
      · omega
      · simp [pow_succ]; ring
    rw [hsucc, pow_add, hf_half]; simp
  have hf_ne1 : a ≠ 1 := by
    intro hcontra
    rw [hcontra, one_pow] at hf_half
    exact hneg1ne hf_half.symm
  -- 2-adic facts about a^k
  have hdecomp : ∀ k : ℕ, k ≠ 0 → k < 2 ^ e → ∃ s u : ℕ, Odd u ∧ k = 2 ^ s * u ∧ s < e := by
    intro k hk0 hklt
    obtain ⟨s, u, hu, hk⟩ := Nat.exists_eq_two_pow_mul_odd hk0
    refine ⟨s, u, hu, hk, ?_⟩
    by_contra hcon
    push_neg at hcon
    have h2s : 2 ^ e ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hcon
    have hu1 : 1 ≤ u := hu.pos
    have : 2 ^ e ≤ k := by
      rw [hk]
      calc 2 ^ e ≤ 2 ^ s := h2s
        _ = 2 ^ s * 1 := (mul_one _).symm
        _ ≤ 2 ^ s * u := Nat.mul_le_mul_left _ hu1
    omega
  have hpow_half_of : ∀ s : ℕ, s < e → (a ^ (2 ^ s)) ^ (2 ^ (e - 1 - s)) = -1 := by
    intro s hs
    rw [← pow_mul, ← pow_add]
    have hexp : s + (e - 1 - s) = e - 1 := by omega
    rw [hexp]
    exact hf_half
  have hpow_full_of : ∀ s : ℕ, s ≤ e → (a ^ (2 ^ s)) ^ (2 ^ (e - s)) = 1 := by
    intro s hs
    rw [← pow_mul, ← pow_add]
    have hexp : s + (e - s) = e := by omega
    rw [hexp]
    exact hf_full
  have hf_ne : ∀ k : ℕ, k ≠ 0 → k < 2 ^ e → a ^ k ≠ 1 := by
    intro k hk0 hklt hcontra
    obtain ⟨s, u, huodd, hk, hs⟩ := hdecomp k hk0 hklt
    set b : ZMod m := a ^ (2 ^ s) with hb
    have hbu : b ^ u = 1 := by
      rw [← pow_mul, ← hk] at *
      exact hcontra
    have hbunit : IsUnit b := ha_unit.pow _
    obtain ⟨B, hB⟩ := hbunit
    have hBu : B ^ u = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      rw [hB]; exact hbu
    have hB2 : B ^ (2 ^ (e - s)) = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      rw [hB]; exact hpow_full_of s (le_of_lt hs)
    have hcop : Nat.Coprime u (2 ^ (e - s)) := by
      have hN : 0 < e - s := by omega
      rw [Nat.coprime_pow_right_iff hN]
      exact Nat.coprime_two_right.mpr huodd
    have hdvd : orderOf B ∣ 1 := by
      have h1 : orderOf B ∣ u := orderOf_dvd_iff_pow_eq_one.mpr hBu
      have h2 : orderOf B ∣ 2 ^ (e - s) := orderOf_dvd_iff_pow_eq_one.mpr hB2
      have h3 := Nat.dvd_gcd h1 h2
      rwa [hcop] at h3
    have hB1 : B = 1 := by
      have : orderOf B = 1 := Nat.dvd_one.mp hdvd
      exact orderOf_eq_one_iff.mp this
    have hb1 : b = 1 := by rw [← hB, hB1]; simp
    have hhalf := hpow_half_of s hs
    rw [← hb, hb1, one_pow] at hhalf
    exact hneg1ne hhalf.symm
  -- periodicity / block repetition for sums
  have block_rep : ∀ (g : ℕ → ZMod m) (B C : ℕ), (∀ j, g (j + C) = g j) →
      ∑ j ∈ Finset.range (B * C), g j = B • ∑ j ∈ Finset.range C, g j := by
    intro g B C hper
    induction B with
    | zero => simp
    | succ B ih =>
      have hBC : (B + 1) * C = B * C + C := by ring
      rw [hBC, Finset.sum_range_add, ih]
      have hshift : ∑ j ∈ Finset.range C, g (B * C + j) = ∑ j ∈ Finset.range C, g j := by
        apply Finset.sum_congr rfl
        intro j _
        -- g (B*C + j) = g j by repeated periodicity: use induction on B directly here
        have hperB : ∀ (B' : ℕ) (j : ℕ), g (B' * C + j) = g j := by
          intro B'
          induction B' with
          | zero => intro j; simp
          | succ B' ihB' =>
            intro j
            have e1 : (B' + 1) * C + j = (B' * C + j) + C := by ring
            rw [e1, hper, ihB']
        exact hperB B j
      rw [hshift, succ_nsmul]
  constructor
  · have hcop : Nat.Coprime (2 ^ e) m := hcop2m.pow_left e
    have h := (ZMod.isUnit_iff_coprime (2 ^ e) m).mpr hcop
    simpa using h
  · refine ⟨hf_ne1, hf_full, ?_⟩
    intro p hp1 hplt
    obtain ⟨s, u, huodd, hp_eq, hs⟩ := hdecomp p (by omega) hplt
    set b : ZMod m := a ^ (2 ^ s) with hb
    have hgoal_eq : ∑ j ∈ Finset.range (2 ^ e), a ^ (j * p) = ∑ j ∈ Finset.range (2 ^ e), (b ^ u) ^ j := by
      apply Finset.sum_congr rfl
      intro j _
      calc a ^ (j * p) = a ^ (2 ^ s * (u * j)) := by rw [hp_eq]; congr 1; ring
        _ = (a ^ (2 ^ s)) ^ (u * j) := pow_mul a _ _
        _ = (b ^ u) ^ j := by rw [← hb, pow_mul]
    rw [hgoal_eq]
    -- period C = 2^(e-s); total range = 2^s * C
    have hrng : (2 ^ e) = 2 ^ s * 2 ^ (e - s) := by
      rw [← pow_add]
      congr 1
      omega
    have hper : ∀ j : ℕ, (b ^ u) ^ (j + 2 ^ (e - s)) = (b ^ u) ^ j := by
      intro j
      have hb1 : b ^ (2 ^ (e - s)) = 1 := by rw [hb]; exact hpow_full_of s (le_of_lt hs)
      have h1 : (b ^ u) ^ (2 ^ (e - s)) = 1 := by
        rw [← pow_mul, mul_comm u _, pow_mul, hb1, one_pow]
      rw [pow_add, h1, mul_one]
    rw [hrng, block_rep (fun j => (b ^ u) ^ j) (2 ^ s) (2 ^ (e - s)) hper]
    -- block sum = 0 by pairing halves
    have hN : 1 ≤ e - s := by omega
    have hC : 2 ^ (e - s) = 2 ^ (e - s - 1) + 2 ^ (e - s - 1) := by
      obtain ⟨N, hN'⟩ : ∃ N, e - s = N + 1 := ⟨e - s - 1, by omega⟩
      rw [hN']
      simp [pow_succ]
      ring
    have hhalf : (b ^ u) ^ (2 ^ (e - s - 1)) = -1 := by
      have hbhalf : b ^ (2 ^ (e - s - 1)) = -1 := by
        have h1 : e - s - 1 = e - 1 - s := by omega
        rw [h1, hb]
        exact hpow_half_of s hs
      rw [← pow_mul, mul_comm u _, pow_mul, hbhalf]
      obtain ⟨v, hv⟩ := huodd
      rw [hv, pow_succ]
      simp
    have hblock : ∑ j ∈ Finset.range (2 ^ (e - s)), (b ^ u) ^ j = 0 := by
      rw [hC, Finset.sum_range_add]
      have hshift : ∑ j ∈ Finset.range (2 ^ (e - s - 1)), (b ^ u) ^ (2 ^ (e - s - 1) + j)
          = -∑ j ∈ Finset.range (2 ^ (e - s - 1)), (b ^ u) ^ j := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add, hhalf]
        simp
      rw [hshift]; simp
    rw [hblock]; simp

end AHU.FFT

theorem solution (n ω : ℕ) (hn : ∃ e : ℕ, 1 ≤ e ∧ n = 2 ^ e) (hω : ∃ f : ℕ, 1 ≤ f ∧ ω = 2 ^ f) :
    IsUnit (n : ZMod (ω ^ (n / 2) + 1)) ∧
      AHU.FFT.IsPrincipalRoot (ω : ZMod (ω ^ (n / 2) + 1)) n :=
  AHU.FFT.theorem_7_5 n ω hn hω

