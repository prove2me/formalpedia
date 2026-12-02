-- Prove2me | solution 1 for NonadaptiveSFT.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:22:49.450565+00:00
-- url     : https://prove2.me/submissions/9b21e46b-6187-4f34-b496-6dfb83a10bf7

import Mathlib
import Definitions.hex_76.hex_e0.Def_NonadaptiveSFT_Subgroups

section
namespace NonadaptiveSFT.Dev.Prop8

open NonadaptiveSFT

noncomputable def psi {a : ℕ} (x : ZMod (2 ^ a)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (2 : ℂ) ^ a)

lemma chi_eq_psi {a d : ℕ} (f t : G a d) : chi f t = psi (pair f t) := rfl

lemma psi_zero {a : ℕ} : psi (0 : ZMod (2 ^ a)) = 1 := by
  simp [psi]

lemma exp_mod (n m : ℕ) (hn : (n : ℂ) ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((m % n : ℕ) : ℂ) / (n : ℂ)) := by
  have hm : (m : ℂ) = n * ((m / n : ℕ) : ℂ) + ((m % n : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod m n).symm
  have : 2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ) =
      2 * Real.pi * Complex.I * ((m % n : ℕ) : ℂ) / (n : ℂ) +
        ((m / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hm]; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma psi_add {a : ℕ} (x y : ZMod (2 ^ a)) : psi (x + y) = psi x * psi y := by
  unfold psi
  rw [← Complex.exp_add, ZMod.val_add]
  have hn : (((2 ^ a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ two_ne_zero
  have : 2 * Real.pi * Complex.I * (x.val : ℂ) / (2 : ℂ) ^ a +
      2 * Real.pi * Complex.I * (y.val : ℂ) / (2 : ℂ) ^ a =
      2 * Real.pi * Complex.I * ((x.val + y.val : ℕ) : ℂ) / ((2 ^ a : ℕ) : ℂ) := by
    push_cast; ring
  rw [this, exp_mod _ _ hn]
  push_cast; rfl

lemma psi_neg_conj {a : ℕ} (x : ZMod (2 ^ a)) : (starRingEnd ℂ) (psi x) = psi (-x) := by
  have h1 : psi x * psi (-x) = 1 := by rw [← psi_add]; simp [psi_zero]
  have h2 : psi x * (starRingEnd ℂ) (psi x) = 1 := by
    unfold psi
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((x.val : ℂ)) / (2 : ℂ) ^ a) =
        -(2 * Real.pi * Complex.I * ((x.val : ℂ)) / (2 : ℂ) ^ a) := by
      simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_natCast]
      ring
    rw [this]; simp
  have hne : psi x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma psi_eq_one {a : ℕ} (x : ZMod (2 ^ a)) : psi x = 1 ↔ x = 0 := by
  constructor
  · intro h
    unfold psi at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hn : (2 : ℂ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have : (x.val : ℂ) = (k : ℂ) * (2 : ℂ) ^ a := by
      have h' : 2 * Real.pi * Complex.I * (x.val : ℂ) =
          k * (2 * Real.pi * Complex.I) * (2 : ℂ) ^ a := by
        rw [← hk]; field_simp
      apply mul_left_cancel₀ hpi
      linear_combination h'
    have h2 : (x.val : ℤ) = k * 2 ^ a := by exact_mod_cast this
    have hlt : x.val < 2 ^ a := ZMod.val_lt x
    have hk0 : 0 ≤ k := by
      by_contra hneg
      push_neg at hneg
      have : k * 2 ^ a < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
      have : (0:ℤ) ≤ x.val := by positivity
      linarith
    have hk1 : k < 1 := by
      by_contra hge
      push_neg at hge
      have : (2:ℤ) ^ a ≤ k * 2 ^ a := by nlinarith [pow_pos (by norm_num : (0:ℤ) < 2) a]
      have : (x.val : ℤ) < 2 ^ a := by exact_mod_cast hlt
      linarith
    have : k = 0 := by omega
    subst this
    have h3 : (x.val : ℤ) = 0 := by rw [h2]; simp
    exact (ZMod.val_eq_zero x).mp (by exact_mod_cast h3)
  · rintro rfl; exact psi_zero

lemma pair_add_left {a d : ℕ} (f g t : G a d) : pair (f + g) t = pair f t + pair g t := by
  simp [pair, add_mul, Finset.sum_add_distrib]

lemma pair_add_right {a d : ℕ} (f s t : G a d) : pair f (s + t) = pair f s + pair f t := by
  simp [pair, mul_add, Finset.sum_add_distrib]

lemma pair_neg_right {a d : ℕ} (f t : G a d) : pair f (-t) = - pair f t := by
  simp [pair]

lemma pair_zero_left {a d : ℕ} (t : G a d) : pair (0 : G a d) t = 0 := by
  simp [pair]

lemma chi_add_left {a d : ℕ} (f g t : G a d) : chi (f + g) t = chi f t * chi g t := by
  simp only [chi_eq_psi, pair_add_left, psi_add]

lemma chi_add_right {a d : ℕ} (f s t : G a d) : chi f (s + t) = chi f s * chi f t := by
  simp only [chi_eq_psi, pair_add_right, psi_add]

lemma chi_conj {a d : ℕ} (f t : G a d) : (starRingEnd ℂ) (chi f t) = chi f (-t) := by
  simp only [chi_eq_psi, pair_neg_right, psi_neg_conj]

lemma chi_zero_left {a d : ℕ} (t : G a d) : chi (0 : G a d) t = 1 := by
  simp [chi_eq_psi, pair_zero_left, psi_zero]

lemma Hsub_zero_mem (a d j : ℕ) : (0 : G a d) ∈ Hsub a d j := by
  unfold Hsub
  split_ifs with h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    refine ⟨fun _ => rfl, fun _ => ⟨0, by simp⟩⟩
  · simp

lemma Hsub_add_mem (a d j : ℕ) {f g : G a d} (hf : f ∈ Hsub a d j) (hg : g ∈ Hsub a d j) :
    f + g ∈ Hsub a d j := by
  unfold Hsub at *
  split_ifs at * with h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    intro i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · simp [(hf i).1 hi, (hg i).1 hi]
    · obtain ⟨m, hm⟩ := (hf i).2 hi
      obtain ⟨m', hm'⟩ := (hg i).2 hi
      exact ⟨m + m', by simp [hm, hm']; ring⟩
  · simp at *; simp [hf, hg]

lemma Hsub_neg_mem (a d j : ℕ) {f : G a d} (hf : f ∈ Hsub a d j) : -f ∈ Hsub a d j := by
  unfold Hsub at *
  split_ifs at * with h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    intro i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · simp [(hf i).1 hi]
    · obtain ⟨m, hm⟩ := (hf i).2 hi
      exact ⟨-m, by simp [hm]⟩
  · simp at *; simp [hf]

lemma mem_Kann {a d j : ℕ} {z : G a d} :
    z ∈ Kann a d j ↔ ∀ h ∈ Hsub a d j, chi h z = 1 := by
  classical
  simp [Kann]

lemma Kann_neg {a d j : ℕ} {z : G a d} (hz : z ∈ Kann a d j) : -z ∈ Kann a d j := by
  rw [mem_Kann] at *
  intro h hh
  rw [← chi_conj, hz h hh]; simp

lemma orth_H {a d : ℕ} (j : ℕ) (u : G a d) :
    ∑ h ∈ Hsub a d j, chi h u = if u ∈ Kann a d j then ((Hsub a d j).card : ℂ) else 0 := by
  classical
  split_ifs with hu
  · rw [mem_Kann] at hu
    rw [Finset.sum_congr rfl (fun h hh => hu h hh)]; simp
  · rw [mem_Kann] at hu
    push_neg at hu
    obtain ⟨h0, hh0, hne⟩ := hu
    have hS : ∑ h ∈ Hsub a d j, chi h u = chi h0 u * ∑ h ∈ Hsub a d j, chi h u := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun h => h - h0) (fun h => h0 + h) ?_ ?_ ?_ ?_ ?_
      · intro h hh
        have := Hsub_add_mem a d j hh (Hsub_neg_mem a d j hh0)
        simpa [sub_eq_add_neg] using this
      · intro h hh; exact Hsub_add_mem _ _ _ hh0 hh
      · intro h _; simp
      · intro h _; simp
      · intro h _; rw [← chi_add_left]; simp
    have : (1 - chi h0 u) * ∑ h ∈ Hsub a d j, chi h u = 0 := by
      linear_combination hS
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h).symm hne
    · exact h

lemma chi_nontrivial {a d : ℕ} (h : G a d) (hh : h ≠ 0) : ∃ u : G a d, chi h u ≠ 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
    by_contra hc; push_neg at hc; exact hh (funext hc)
  refine ⟨Pi.single i 1, ?_⟩
  rw [chi_eq_psi, Ne, psi_eq_one]
  simpa [pair, Pi.single_apply] using hi

lemma sum_chi_univ {a d : ℕ} (h : G a d) :
    ∑ u : G a d, chi h u = if h = 0 then ((2 : ℂ) ^ (a * d)) else 0 := by
  classical
  split_ifs with hh
  · subst hh
    simp only [chi_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp [Fintype.card_fun, ZMod.card, pow_mul]
  · obtain ⟨u0, hu0⟩ := chi_nontrivial h hh
    have hS : ∑ u : G a d, chi h u = chi h u0 * ∑ u : G a d, chi h u := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft u0) _ _ (fun u => by
        simp [chi_add_right])).symm
    have : (1 - chi h u0) * ∑ u : G a d, chi h u = 0 := by linear_combination hS
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (sub_eq_zero.mp h').symm hu0
    · exact h'

lemma card_mul {a d : ℕ} (j : ℕ) :
    ((Hsub a d j).card : ℂ) * (Kann a d j).card = (2 : ℂ) ^ (a * d) := by
  classical
  have h1 : ∑ h ∈ Hsub a d j, ∑ u : G a d, chi h u = (2 : ℂ) ^ (a * d) := by
    rw [Finset.sum_eq_single (0 : G a d)]
    · simp [sum_chi_univ]
    · intro h _ hne; simp [sum_chi_univ, hne]
    · intro h; exact absurd (Hsub_zero_mem a d j) h
  rw [Finset.sum_comm] at h1
  simp only [orth_H] at h1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const] at h1
  have : (Finset.univ.filter fun u : G a d => u ∈ Kann a d j) = Kann a d j := by
    ext; simp
  rw [this] at h1
  rw [← h1]; simp [mul_comm]

lemma Kann_pos {a d : ℕ} (j : ℕ) : (Kann a d j).card ≠ 0 := by
  intro h
  have := card_mul (a := a) (d := d) j
  rw [h] at this
  exact (pow_ne_zero (a*d) (two_ne_zero : (2:ℂ) ≠ 0)) (by simpa using this.symm)

lemma part1 (a d : ℕ) (v : G a d) (j : ℕ) (R : G a d → ℂ) (t : G a d) :
    hproj v j R t =
      (1 / ((Kann a d j).card : ℂ)) * ∑ z ∈ Kann a d j, R (t + z) * (starRingEnd ℂ) (chi v z) := by
  classical
  have hN : (2 : ℂ) ^ (a * d) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hK : ((Kann a d j).card : ℂ) ≠ 0 := by exact_mod_cast Kann_pos j
  have hcm := card_mul (a := a) (d := d) j
  -- step 1: reindex coset
  have e1 : hproj v j R t = ∑ h ∈ Hsub a d j, hat R (v + h) * chi (v + h) t := by
    unfold hproj coset
    refine Finset.sum_nbij' (fun f => f - v) (fun h => v + h) ?_ ?_ ?_ ?_ ?_
    · intro f hf; simpa using hf
    · intro h hh; simpa using hh
    · intro f _; simp
    · intro h _; simp
    · intro f _; simp
  have e2 : ∀ h : G a d, hat R (v + h) * chi (v + h) t =
      (1 / (2 : ℂ) ^ (a * d)) * ∑ s, R s * (chi v (t + -s) * chi h (t + -s)) := by
    intro h
    unfold hat
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [chi_conj, ← chi_add_left, mul_assoc, ← chi_add_right]
    rw [add_comm (-s) t]
  have e3 : ∀ s : G a d, ∑ h ∈ Hsub a d j, R s * (chi v (t + -s) * chi h (t + -s)) =
      if t + -s ∈ Kann a d j then ((Hsub a d j).card : ℂ) * (R s * chi v (t + -s)) else 0 := by
    intro s
    have ho := orth_H (a := a) (d := d) j (t + -s)
    have : ∑ h ∈ Hsub a d j, R s * (chi v (t + -s) * chi h (t + -s)) =
        R s * chi v (t + -s) * ∑ h ∈ Hsub a d j, chi h (t + -s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun h _ => by ring)
    rw [this, ho]
    split_ifs
    · ring
    · simp
  rw [e1, Finset.sum_congr rfl (fun h _ => e2 h), ← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun s _ => e3 s)]
  have e4 : (1 / (2 : ℂ) ^ (a * d)) * ((Hsub a d j).card : ℂ) = 1 / ((Kann a d j).card : ℂ) := by
    have hH : ((Hsub a d j).card : ℂ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hcm; exact hN hcm.symm
    rw [← hcm]; field_simp
  have e5 : ∑ s : G a d, (if t + -s ∈ Kann a d j then ((Hsub a d j).card : ℂ) * (R s * chi v (t + -s)) else 0)
      = ((Hsub a d j).card : ℂ) * ∑ z ∈ Kann a d j, R (t + z) * (starRingEnd ℂ) (chi v z) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij' (fun s => s - t) (fun z => t + z) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have := Kann_neg hs
      simpa [neg_add, add_comm, sub_eq_add_neg] using this
    · intro z hz
      have := Kann_neg hz
      simpa using this
    · intro s _; simp
    · intro z _; simp
    · intro s _
      rw [chi_conj]; simp [sub_eq_add_neg]
  rw [e5, ← mul_assoc, e4]

lemma two_pow_a_zero (a : ℕ) : (2 : ZMod (2 ^ a)) ^ a = 0 := by
  have : ((2 ^ a : ℕ) : ZMod (2 ^ a)) = 0 := ZMod.natCast_self _
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  exact this

lemma mem_Hsub {a d j : ℕ} (hj : j < a * d) {f : G a d} :
    f ∈ Hsub a d j ↔ ∀ i : Fin d,
        ((i : ℕ) < j / a → f i = 0) ∧ ((i : ℕ) = j / a → ∃ m : ZMod (2 ^ a), f i = 2 ^ (j % a) * m) := by
  classical
  simp [Hsub, hj]

lemma part2 (a d : ℕ) (ha : 1 ≤ a) (j : ℕ) (hj : j < a * d) (z : G a d) :
    z ∈ Kann a d j ↔ ∀ i : Fin d,
        ((i : ℕ) = j / a → ∃ m : ZMod (2 ^ a), z i = 2 ^ (a - j % a) * m) ∧
        (j / a < (i : ℕ) → z i = 0) := by
  classical
  have hc : j % a < a := Nat.mod_lt _ ha
  rw [mem_Kann]
  constructor
  · intro hz i
    constructor
    · intro hi
      have hmem : (Pi.single i (2 ^ (j % a)) : G a d) ∈ Hsub a d j := by
        rw [mem_Hsub hj]
        intro i'
        by_cases h : i' = i
        · subst h
          refine ⟨fun h' => by omega, fun _ => ⟨1, by simp⟩⟩
        · refine ⟨fun _ => by simp [Pi.single_apply, h], fun h' => ?_⟩
          exact absurd (Fin.ext (h'.trans hi.symm)) h
      have h1 := hz _ hmem
      rw [chi_eq_psi, psi_eq_one] at h1
      have h2 : (2 : ZMod (2 ^ a)) ^ (j % a) * z i = 0 := by
        simpa [pair, Pi.single_apply] using h1
      have h3 : ((2 ^ (j % a) * (z i).val : ℕ) : ZMod (2 ^ a)) = 0 := by
        push_cast; simpa using h2
      rw [ZMod.natCast_eq_zero_iff] at h3
      have h4 : 2 ^ (j % a) * 2 ^ (a - j % a) ∣ 2 ^ (j % a) * (z i).val := by
        rw [← pow_add, Nat.add_sub_cancel' hc.le]; exact h3
      obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_left (by positivity) h4
      refine ⟨(m : ZMod (2 ^ a)), ?_⟩
      have : z i = ((z i).val : ZMod (2 ^ a)) := (ZMod.natCast_zmod_val _).symm
      rw [this, hm]; push_cast; ring
    · intro hi
      have hmem : (Pi.single i 1 : G a d) ∈ Hsub a d j := by
        rw [mem_Hsub hj]
        intro i'
        by_cases h : i' = i
        · subst h
          exact ⟨fun h' => by omega, fun h' => by omega⟩
        · exact ⟨fun _ => by simp [h], fun _ => ⟨0, by simp [h]⟩⟩
      have h1 := hz _ hmem
      rw [chi_eq_psi, psi_eq_one] at h1
      simpa [pair, Pi.single_apply] using h1
  · intro hz h hh
    rw [chi_eq_psi, psi_eq_one]
    rw [mem_Hsub hj] at hh
    unfold pair
    refine Finset.sum_eq_zero (fun i _ => ?_)
    obtain ⟨hz1, hz2⟩ := hz i
    obtain ⟨hh1, hh2⟩ := hh i
    rcases lt_trichotomy (i : ℕ) (j / a) with h' | h' | h'
    · simp [hh1 h']
    · obtain ⟨m, hm⟩ := hh2 h'
      obtain ⟨m', hm'⟩ := hz1 h'
      rw [hm, hm']
      have : (2 : ZMod (2 ^ a)) ^ (j % a) * m * (2 ^ (a - j % a) * m') =
          2 ^ (j % a + (a - j % a)) * (m * m') := by ring
      rw [this, Nat.add_sub_cancel' hc.le, two_pow_a_zero]; simp
    · simp [hz2 h']

lemma part3 (a d : ℕ) : Kann a d (a * d) = Finset.univ := by
  classical
  ext z
  simp only [Finset.mem_univ, iff_true]
  rw [mem_Kann]
  intro h hh
  have : ¬ (a * d < a * d) := lt_irrefl _
  simp [Hsub, this] at hh
  subst hh
  exact chi_zero_left z

end NonadaptiveSFT.Dev.Prop8

namespace NonadaptiveSFT

theorem chk_proposition_8 (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    (∀ (v : G a d) (j : ℕ), j ≤ a * d → ∀ (R : G a d → ℂ) (t : G a d),
      hproj v j R t =
        (1 / ((Kann a d j).card : ℂ)) * ∑ z ∈ Kann a d j, R (t + z) * (starRingEnd ℂ) (chi v z)) ∧
    (∀ j : ℕ, j < a * d → ∀ z : G a d,
      z ∈ Kann a d j ↔ ∀ i : Fin d,
        ((i : ℕ) = j / a → ∃ m : ZMod (2 ^ a), z i = 2 ^ (a - j % a) * m) ∧
        (j / a < (i : ℕ) → z i = 0)) ∧
    Kann a d (a * d) = Finset.univ :=
  ⟨fun v j _ R t => Dev.Prop8.part1 a d v j R t,
   fun j hj z => Dev.Prop8.part2 a d ha j hj z,
   Dev.Prop8.part3 a d⟩

end NonadaptiveSFT
end

theorem solution : type_of% @NonadaptiveSFT.chk_proposition_8 := @NonadaptiveSFT.chk_proposition_8
