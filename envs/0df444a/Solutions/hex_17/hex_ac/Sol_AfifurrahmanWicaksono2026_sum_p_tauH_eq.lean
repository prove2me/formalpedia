-- Prove2me | solution 1 for AfifurrahmanWicaksono2026.sum_p_tauH_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:22:27.086396+00:00
-- url     : https://prove2.me/submissions/40c8e1f6-f8b1-4e07-ba19-8189d29fe707

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib
open AfifurrahmanWicaksono2026

open Polynomial

theorem solution (H : ℕ) :
    ∑ p ∈ Finset.Icc 1 H, p * tauH H (p ^ 2) = sumKXphi H := by
  have struct_lem : ∀ (p q r : ℕ), 1 ≤ q → 1 ≤ r → p ^ 2 = q * r →
      ∃ m k g : ℕ, 1 ≤ m ∧ 1 ≤ k ∧ 1 ≤ g ∧ Nat.Coprime k m ∧ p = g * m * k ∧ q = g * m ^ 2 ∧ r = g * k ^ 2 := by
    intro p q r hq hr h
    have hg : 0 < Nat.gcd q r := Nat.gcd_pos_of_pos_left _ (by omega)
    obtain ⟨a, b, hab, ha, hb⟩ := Nat.exists_coprime q r
    set g := Nat.gcd q r with hgdef
    have hgp : g ∣ p := by
      have : g ^ 2 ∣ p ^ 2 := by rw [h, ha, hb]; exact ⟨a * b, by ring⟩
      exact (Nat.pow_dvd_pow_iff (by norm_num)).mp this
    obtain ⟨c, hc⟩ := hgp
    have hcab : a * b = c ^ 2 := by
      have : g ^ 2 * (a * b) = g ^ 2 * c ^ 2 := by
        calc g ^ 2 * (a * b) = (a * g) * (b * g) := by ring
          _ = p ^ 2 := by rw [← ha, ← hb, h]
          _ = g ^ 2 * c ^ 2 := by rw [hc]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    have hu : IsUnit (gcd a b) := by
      rw [show gcd a b = 1 from hab]; exact isUnit_one
    obtain ⟨m, hm⟩ := exists_eq_pow_of_mul_eq_pow hu hcab
    have hu' : IsUnit (gcd b a) := by
      rw [show gcd b a = 1 from hab.symm]; exact isUnit_one
    obtain ⟨k, hk⟩ := exists_eq_pow_of_mul_eq_pow hu' (by rw [mul_comm]; exact hcab)
    have hcmk : c = m * k := by
      have : c ^ 2 = (m * k) ^ 2 := by rw [← hcab, hm, hk]; ring
      exact Nat.pow_left_injective (by norm_num) this
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hm; subst hm; simp at ha; omega
      · exact h0
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hk; subst hk; simp at hb; omega
      · exact h0
    refine ⟨m, k, g, hm1, hk1, hg, ?_, ?_, ?_, ?_⟩
    · have : Nat.Coprime (k ^ 2) (m ^ 2) := by rw [← hk, ← hm]; exact hab.symm
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp this)
    · rw [hc, hcmk]; ring
    · rw [ha, hm]; ring
    · rw [hb, hk]; ring
  have copsum : ∀ m : ℕ, 1 ≤ m → 2 * ∑ k ∈ (Finset.Ico 1 (1 + m)).filter (fun k => Nat.Coprime m k), k
      = m * Nat.totient m + (if m = 1 then 1 else 0) := by
    intro m hm
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have : m = 1 := by omega
      subst this; decide
    · rw [if_neg (by omega), Nat.add_zero]
      set S := (Finset.Ico 1 (1 + m)).filter (fun k => Nat.Coprime m k) with hS
      have hlt : ∀ k ∈ S, 1 ≤ k ∧ k < m := by
        intro k hk
        simp only [hS, Finset.mem_filter, Finset.mem_Ico] at hk
        refine ⟨hk.1.1, ?_⟩
        by_contra hc
        have : k = m := by omega
        subst this
        have h2 : Nat.gcd k k = 1 := hk.2
        rw [Nat.gcd_self] at h2
        omega
      have hrefl : ∑ k ∈ S, k = ∑ k ∈ S, (m - k) := by
        apply Finset.sum_nbij' (fun k => m - k) (fun k => m - k)
        · intro k hk
          have := hlt k hk
          simp only [hS, Finset.mem_filter, Finset.mem_Ico, Finset.mem_coe] at hk ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          exact (Nat.coprime_self_sub_right (by omega)).mpr hk.2
        · intro k hk
          have := hlt k hk
          simp only [hS, Finset.mem_filter, Finset.mem_Ico, Finset.mem_coe] at hk ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          exact (Nat.coprime_self_sub_right (by omega)).mpr hk.2
        · intro k hk; have := hlt k hk; omega
        · intro k hk; have := hlt k hk; omega
        · intro k hk; have := hlt k hk; omega
      have hcard : S.card = Nat.totient m := by
        rw [hS]; exact Nat.filter_coprime_Ico_eq_totient m 1
      calc 2 * ∑ k ∈ S, k = ∑ k ∈ S, k + ∑ k ∈ S, (m - k) := by rw [← hrefl]; ring
        _ = ∑ k ∈ S, m := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun k hk => by have := hlt k hk; omega)
        _ = m * Nat.totient m := by rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
  classical
  set Mf := (Finset.Icc 1 H ×ˢ Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
    (fun x : ℕ × ℕ × ℕ => x.1 ^ 2 = x.2.1 * x.2.2) with hMf
  set T := (Finset.Icc 1 (Nat.sqrt H)).sigma
    (fun m => ((Finset.Ico 1 (1 + m)).filter (fun k => Nat.Coprime m k)) ×ˢ Finset.Icc 1 (H / m ^ 2)) with hT
  have hL : ∑ p ∈ Finset.Icc 1 H, p * tauH H (p ^ 2) = ∑ x ∈ Mf, x.1 := by
    rw [hMf, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    unfold tauH
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x.1 * x.2 = p ^ 2
    · rw [if_pos hx, if_pos hx.symm, mul_one]
    · rw [if_neg hx, if_neg (fun h => hx h.symm), mul_zero]
  have h1 : ∑ x ∈ Mf.filter (fun x => x.2.2 ≤ x.2.1), x.1 = ∑ y ∈ T, y.2.2 * y.1 * y.2.1 := by
    symm
    apply Finset.sum_bij (fun y _ => (y.2.2 * y.1 * y.2.1, y.2.2 * y.1 ^ 2, y.2.2 * y.2.1 ^ 2))
    · rintro ⟨m, k, g⟩ hy
      simp only [hT, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_Ico] at hy
      obtain ⟨⟨hm1, hm2⟩, ⟨⟨hk1, hk2⟩, hcop⟩, hg1, hg2⟩ := hy
      have hgm : g * m ^ 2 ≤ H := (Nat.le_div_iff_mul_le (by positivity)).mp hg2
      have hkm : k ≤ m := by omega
      have hk2m : g * k ^ 2 ≤ g * m ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkm 2)
      have hgmk : g * m * k ≤ g * m ^ 2 := by
        rw [pow_two, ← mul_assoc]; exact Nat.mul_le_mul_left _ hkm
      simp only [hMf, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨?_, by omega⟩, ⟨?_, by omega⟩, ?_, by omega⟩, by ring⟩, hk2m⟩
      · have : 1 ≤ g * m * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
        exact this
      · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · rintro ⟨m, k, g⟩ hy ⟨m', k', g'⟩ hy' he
      simp only [hT, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_Ico] at hy hy'
      simp only [Prod.mk.injEq] at he
      obtain ⟨_, h2, h3⟩ := he
      have gg : ∀ m k g : ℕ, Nat.Coprime m k → Nat.gcd (g * m ^ 2) (g * k ^ 2) = g := by
        intro m k g hc
        rw [Nat.gcd_mul_left, Nat.Coprime.pow 2 2 hc, mul_one]
      have hgg : g = g' := by
        rw [← gg m k g hy.2.1.2, ← gg m' k' g' hy'.2.1.2, h2, h3]
      subst hgg
      have hg0 : 0 < g := by omega
      have hmm : m = m' := Nat.pow_left_injective (by norm_num) (Nat.eq_of_mul_eq_mul_left hg0 h2)
      have hkk : k = k' := Nat.pow_left_injective (by norm_num) (Nat.eq_of_mul_eq_mul_left hg0 h3)
      subst hmm; subst hkk; rfl
    · rintro ⟨p, q, r⟩ hx
      simp only [hMf, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      obtain ⟨⟨⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩, hr1, hr2⟩, hpqr⟩, hrq⟩ := hx
      obtain ⟨m, k, g, hm1, hk1, hg1, hcop, rfl, rfl, rfl⟩ := struct_lem p q r hq1 hr1 hpqr
      have hkm : k ≤ m := by
        have : k ^ 2 ≤ m ^ 2 := Nat.le_of_mul_le_mul_left hrq (by omega)
        exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
      refine ⟨⟨m, k, g⟩, ?_, rfl⟩
      simp only [hT, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_Ico]
      have hm2 : m ^ 2 ≤ H := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hq2
      refine ⟨⟨hm1, Nat.le_sqrt'.mpr hm2⟩, ⟨⟨hk1, by omega⟩, hcop.symm⟩, hg1, ?_⟩
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr hq2
    · intro y _; rfl
  have h3 : ∑ x ∈ Mf.filter (fun x => ¬ x.2.2 ≤ x.2.1), x.1 = ∑ x ∈ Mf.filter (fun x => x.2.2 < x.2.1), x.1 := by
    apply Finset.sum_nbij' (fun x => (x.1, x.2.2, x.2.1)) (fun x => (x.1, x.2.2, x.2.1))
    · rintro ⟨p, q, r⟩ hx
      simp only [hMf, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe, not_le] at hx ⊢
      refine ⟨⟨⟨hx.1.1.1, hx.1.1.2.2, hx.1.1.2.1⟩, by rw [hx.1.2]; ring⟩, hx.2⟩
    · rintro ⟨p, q, r⟩ hx
      simp only [hMf, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe, not_le] at hx ⊢
      refine ⟨⟨⟨hx.1.1.1, hx.1.1.2.2, hx.1.1.2.1⟩, by rw [hx.1.2]; ring⟩, hx.2⟩
    · intro x _; rfl
    · intro x _; rfl
    · intro x _; rfl
  have h4 : ∑ x ∈ Mf.filter (fun x => x.2.2 ≤ x.2.1), x.1
      = ∑ x ∈ Mf.filter (fun x => x.2.2 < x.2.1), x.1 + ∑ g ∈ Finset.Icc 1 H, g := by
    have e1 := Finset.sum_filter_add_sum_filter_not (Mf.filter (fun x => x.2.2 ≤ x.2.1))
      (fun x => x.2.2 < x.2.1) (fun x => x.1)
    have ea : (Mf.filter (fun x => x.2.2 ≤ x.2.1)).filter (fun x => x.2.2 < x.2.1)
        = Mf.filter (fun x => x.2.2 < x.2.1) := by
      ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h, le_of_lt h'⟩, h'⟩
    have eb : (Mf.filter (fun x => x.2.2 ≤ x.2.1)).filter (fun x => ¬ x.2.2 < x.2.1)
        = (Finset.Icc 1 H).image (fun g => (g, g, g)) := by
      ext ⟨p, q, r⟩
      simp only [hMf, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩, hr1, hr2⟩, hpqr⟩, h1⟩, h2⟩
        have hqr : r = q := by omega
        have hsq : p ^ 2 = r ^ 2 := by rw [hpqr, hqr]; ring
        have hpr : p = r := Nat.pow_left_injective (by norm_num) hsq
        exact ⟨p, ⟨hp1, hp2⟩, rfl, by omega, by omega⟩
      · rintro ⟨g, ⟨hg1, hg2⟩, rfl, rfl, rfl⟩
        exact ⟨⟨⟨⟨⟨hg1, hg2⟩, ⟨hg1, hg2⟩, hg1, hg2⟩, by ring⟩, le_refl _⟩, lt_irrefl _⟩
    rw [ea, eb, Finset.sum_image (fun a _ b _ h => by simpa using h)] at e1
    simp only at e1
    omega
  have h5 := Finset.sum_filter_add_sum_filter_not Mf (fun x => x.2.2 ≤ x.2.1) (fun x => x.1)
  have hTsum : ∑ y ∈ T, y.2.2 * y.1 * y.2.1 = ∑ m ∈ Finset.Icc 1 (Nat.sqrt H),
      m * (∑ k ∈ (Finset.Ico 1 (1 + m)).filter (fun k => Nat.Coprime m k), k) *
        (∑ g ∈ Finset.Icc 1 (H / m ^ 2), g) := by
    rw [hT, Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by first | (dsimp only; ring) | ring)
  have hR : sumKXphi H = ∑ m ∈ Finset.Icc 1 (Nat.sqrt H),
      (∑ g ∈ Finset.Icc 1 (H / m ^ 2), g) * (m * Nat.totient m) * m := by
    unfold sumKXphi
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sqrt_le_self H))]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun g _ => by ring)
    · intro x hx hx'
      simp only [Finset.mem_Icc, not_and, not_le] at hx hx'
      have hlt : Nat.sqrt H < x := hx' hx.1
      have : H < x ^ 2 := Nat.sqrt_lt'.mp hlt
      rw [Nat.div_eq_of_lt this]
      simp
  have hcomb : 2 * ∑ y ∈ T, y.2.2 * y.1 * y.2.1 = sumKXphi H + ∑ g ∈ Finset.Icc 1 H, g := by
    rw [hTsum, hR, Finset.mul_sum]
    have : ∀ m ∈ Finset.Icc 1 (Nat.sqrt H),
        2 * (m * (∑ k ∈ (Finset.Ico 1 (1 + m)).filter (fun k => Nat.Coprime m k), k) *
          (∑ g ∈ Finset.Icc 1 (H / m ^ 2), g))
        = (∑ g ∈ Finset.Icc 1 (H / m ^ 2), g) * (m * Nat.totient m) * m
          + (if m = 1 then ∑ g ∈ Finset.Icc 1 H, g else 0) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have := copsum m hm1
      calc 2 * (m * (∑ k ∈ (Finset.Ico 1 (1 + m)).filter (fun k => Nat.Coprime m k), k) *
            (∑ g ∈ Finset.Icc 1 (H / m ^ 2), g))
          = m * (2 * ∑ k ∈ (Finset.Ico 1 (1 + m)).filter (fun k => Nat.Coprime m k), k) *
            (∑ g ∈ Finset.Icc 1 (H / m ^ 2), g) := by ring
        _ = _ := by
          rw [this]
          by_cases h1 : m = 1
          · subst h1; simp; ring
          · rw [if_neg h1, if_neg h1]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
    by_cases h1m : 1 ∈ Finset.Icc 1 (Nat.sqrt H)
    · rw [if_pos h1m]
    · rw [if_neg h1m]
      have : H = 0 := by
        by_contra hne
        exact h1m (Finset.mem_Icc.mpr ⟨le_refl _, Nat.le_sqrt.mpr (by omega)⟩)
      subst this; simp
  have := h3
  omega


