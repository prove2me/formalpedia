-- Prove2me | solution 1 for AfifurrahmanWicaksono2026.M_HH_formula
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:19:53.205571+00:00
-- url     : https://prove2.me/submissions/44ea146d-68a6-43d4-975c-be599288893b

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib
open AfifurrahmanWicaksono2026

open Polynomial

theorem solution (H : ℕ) :
    (M H H : ℤ) = 2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt H), (Nat.totient m * (H / m ^ 2) : ℕ) - H := by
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
  classical
  set Mf := (Finset.Icc 1 H ×ˢ Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
    (fun x : ℕ × ℕ × ℕ => x.1 ^ 2 = x.2.1 * x.2.2) with hMf
  have hM : M H H = Mf.card := rfl
  set T := (Finset.Icc 1 (Nat.sqrt H)).sigma
    (fun m => ((Finset.Ico 1 (1 + m)).filter (fun k => Nat.Coprime m k)) ×ˢ Finset.Icc 1 (H / m ^ 2)) with hT
  have hTcard : T.card = ∑ m ∈ Finset.Icc 1 (Nat.sqrt H), Nat.totient m * (H / m ^ 2) := by
    rw [hT, Finset.card_sigma]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.card_product, Nat.filter_coprime_Ico_eq_totient, Nat.card_Icc]
    rfl
  -- part with r ≤ q
  have h1 : (Mf.filter (fun x => x.2.2 ≤ x.2.1)).card = T.card := by
    symm
    apply Finset.card_bij (fun y _ => (y.2.2 * y.1 * y.2.1, y.2.2 * y.1 ^ 2, y.2.2 * y.2.1 ^ 2))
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
  -- swap symmetry
  have h2 : (Mf.filter (fun x => ¬ x.2.2 ≤ x.2.1)).card = (Mf.filter (fun x => x.2.1 < x.2.2)).card := by
    congr 1; ext x; simp only [Finset.mem_filter, not_le]
  have h3 : (Mf.filter (fun x => x.2.1 < x.2.2)).card = (Mf.filter (fun x => x.2.2 < x.2.1)).card := by
    apply Finset.card_nbij' (fun x => (x.1, x.2.2, x.2.1)) (fun x => (x.1, x.2.2, x.2.1))
    · rintro ⟨p, q, r⟩ hx
      simp only [hMf, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe] at hx ⊢
      refine ⟨⟨⟨hx.1.1.1, hx.1.1.2.2, hx.1.1.2.1⟩, by rw [hx.1.2]; ring⟩, hx.2⟩
    · rintro ⟨p, q, r⟩ hx
      simp only [hMf, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_coe] at hx ⊢
      refine ⟨⟨⟨hx.1.1.1, hx.1.1.2.2, hx.1.1.2.1⟩, by rw [hx.1.2]; ring⟩, hx.2⟩
    · intro x _; rfl
    · intro x _; rfl
  have h4 : (Mf.filter (fun x => x.2.2 ≤ x.2.1)).card
      = (Mf.filter (fun x => x.2.2 < x.2.1)).card + H := by
    have e1 := Finset.card_filter_add_card_filter_not (s := Mf.filter (fun x => x.2.2 ≤ x.2.1))
      (p := fun x => x.2.2 < x.2.1)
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
    rw [ea, eb, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Icc] at e1
    omega
  have h5 := Finset.card_filter_add_card_filter_not (s := Mf) (p := fun x => x.2.2 ≤ x.2.1)
  rw [hM, ← h5, h2, h3, ← hTcard]
  omega


