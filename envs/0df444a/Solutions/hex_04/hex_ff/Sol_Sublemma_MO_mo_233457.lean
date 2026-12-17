-- Prove2me | solution 1 for Sublemma.MO.mo_233457
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:30:28.247885+00:00
-- url     : https://prove2.me/submissions/00318948-e451-41ce-8cef-a01bc757a5a9

import Mathlib

set_option autoImplicit false

namespace OMA.Am59

def A (q n : ℕ) : ℕ := ∏ k ∈ Finset.range n, (q ^ n - q ^ k)

lemma A_succ (q n : ℕ) : A q (n + 1) = A q n * (q ^ n * (q ^ (n + 1) - 1)) := by
  unfold A
  rw [Finset.prod_range_succ']
  have h : ∀ k ∈ Finset.range n, q ^ (n + 1) - q ^ (k + 1) = q * (q ^ n - q ^ k) := by
    intro k _
    rw [pow_succ, pow_succ, Nat.mul_comm (q ^ n) q, Nat.mul_comm (q ^ k) q, ← Nat.mul_sub]
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_range, pow_zero]
  ring

lemma r_ge (q M : ℕ) (hq : 2 ≤ q) (hM : 1 ≤ M) : 6 ≤ q ^ M * (q ^ (M + 1) - 1) := by
  have h1 : 2 ≤ q ^ M := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ M := Nat.pow_le_pow_right (by omega) hM
  have h2 : 4 ≤ q ^ (M + 1) := by
    rw [pow_succ]
    calc 4 = 2 * 2 := by norm_num
      _ ≤ q ^ M * q := Nat.mul_le_mul h1 hq
  calc 6 = 2 * 3 := by norm_num
    _ ≤ q ^ M * (q ^ (M + 1) - 1) := Nat.mul_le_mul h1 (by omega)

lemma A_pos (q n : ℕ) (hq : 2 ≤ q) : 0 < A q n := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
    rw [A_succ]
    have h1 : 0 < q ^ n := pow_pos (by omega) n
    have h2 : 1 < q ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (by omega)
    exact Nat.mul_pos ih (Nat.mul_pos h1 (by omega))

lemma A_dvd (q n N : ℕ) (h : n ≤ N) : A q n ∣ A q N := by
  induction N, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ N _ ih => rw [A_succ]; exact ih.mul_right _

lemma A_grow (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) (k : ℕ) :
    A q N * 6 ^ k ≤ A q (N + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, A_succ, pow_succ]
    have := r_ge q (N + k) hq (by omega)
    calc A q N * (6 ^ k * 6) = (A q N * 6 ^ k) * 6 := by ring
      _ ≤ A q (N + k) * (q ^ (N + k) * (q ^ (N + k + 1) - 1)) := Nat.mul_le_mul ih this

lemma exists_dvd (q s : ℕ) (hq : 2 ≤ q) (hs : 0 < s) : ∃ n, s ∣ A q n := by
  have : NeZero s := ⟨hs.ne'⟩
  have key : ∀ i i' : ℕ, i < i' → ((q : ZMod s)) ^ i = (q : ZMod s) ^ i' → ∃ n, s ∣ A q n := by
    intro i i' hlt h
    refine ⟨i', ?_⟩
    have h' : ((q ^ i : ℕ) : ZMod s) = ((q ^ i' : ℕ) : ZMod s) := by simpa using h
    have hm : q ^ i ≡ q ^ i' [MOD s] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h'
    have hle : q ^ i ≤ q ^ i' := Nat.pow_le_pow_right (by omega) hlt.le
    have hd : s ∣ q ^ i' - q ^ i := (Nat.modEq_iff_dvd' hle).1 hm
    have hmem : (q ^ i' - q ^ i) ∣ A q i' :=
      Finset.dvd_prod_of_mem (fun k => q ^ i' - q ^ k) (Finset.mem_range.2 hlt)
    exact hd.trans hmem
  obtain ⟨i, i', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => ((q : ZMod s)) ^ i)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key i i' hlt heq
  · exact key i' i hgt heq.symm

lemma term_eq (q n : ℕ) (hq : 2 ≤ q) :
    1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k)) = 1 / (A q n : ℝ) := by
  unfold A
  rw [Nat.cast_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have : q ^ k ≤ q ^ n := Nat.pow_le_pow_right (by omega) (Finset.mem_range.1 hk).le
  rw [Nat.cast_sub this]
  push_cast
  ring

lemma irr (q : ℕ) (hq : 2 ≤ q) : Irrational (∑' n : ℕ, (1 : ℝ) / (A q n : ℝ)) := by
  rintro ⟨r, hr⟩
  have hApos : ∀ n, (0 : ℝ) < A q n := fun n => by exact_mod_cast A_pos q n hq
  have hb : ∀ N, 1 ≤ N → ∀ k, (A q N : ℝ) * (1 / (A q (N + k) : ℝ)) ≤ (1 / 6) ^ k := by
    intro N hN k
    have h := A_grow q N hq hN k
    have h' : (A q N : ℝ) * 6 ^ k ≤ A q (N + k) := by exact_mod_cast h
    rw [mul_one_div, div_le_iff₀ (hApos _)]
    have e : (A q N : ℝ) = ((A q N : ℝ) * 6 ^ k) * (1 / 6) ^ k := by
      rw [mul_assoc, ← mul_pow]; norm_num
    calc (A q N : ℝ) = ((A q N : ℝ) * 6 ^ k) * (1 / 6) ^ k := e
      _ ≤ (A q (N + k) : ℝ) * (1 / 6) ^ k := by gcongr
      _ = (1 / 6) ^ k * (A q (N + k) : ℝ) := mul_comm _ _
  have hs1 : Summable (fun k => (1 : ℝ) / (A q (k + 1) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      ((summable_geometric_of_lt_one (r := (1 / 6 : ℝ)) (by norm_num) (by norm_num)).div_const
        (A q 1 : ℝ))
    · exact (one_div_pos.2 (hApos _)).le
    · have h := hb 1 le_rfl k
      rw [add_comm k 1]
      rw [le_div_iff₀ (hApos 1)]
      linarith [h]
  have hts : Summable (fun n => (1 : ℝ) / (A q n : ℝ)) :=
    (summable_nat_add_iff 1).1 hs1
  obtain ⟨n0, hn0⟩ := exists_dvd q r.den hq r.den_pos
  set N := max n0 1 with hNdef
  have hN : 1 ≤ N := le_max_right _ _
  have hdiv : r.den ∣ A q N := hn0.trans (A_dvd q n0 N (le_max_left _ _))
  obtain ⟨c, hc⟩ := hdiv
  have hsplit := hts.sum_add_tsum_nat_add (N + 1)
  set tail := ∑' i, (1 : ℝ) / (A q (i + (N + 1)) : ℝ) with htail
  have hX : (r : ℝ) = (∑ i ∈ Finset.range (N + 1), (1 : ℝ) / (A q i : ℝ)) + tail := by
    rw [hr, hsplit]
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  have h1 : (A q N : ℝ) * (r : ℝ) = ((c * r.num : ℤ) : ℝ) := by
    rw [hc, Rat.cast_def]
    push_cast
    field_simp
  have h2 : (A q N : ℝ) * (∑ i ∈ Finset.range (N + 1), (1 : ℝ) / (A q i : ℝ))
      = ((∑ i ∈ Finset.range (N + 1), A q N / A q i : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hdi : A q i ∣ A q N := A_dvd q i N (by have := Finset.mem_range.1 hi; omega)
    rw [Nat.cast_div hdi (hApos i).ne', mul_one_div]
  have htsum : Summable (fun i => (1 : ℝ) / (A q (i + (N + 1)) : ℝ)) :=
    (summable_nat_add_iff (N + 1)).2 hts
  have h3 : (A q N : ℝ) * tail ≤ 1 / 5 := by
    rw [htail, ← tsum_mul_left]
    have hg : Summable (fun i : ℕ => (1 / 6 : ℝ) ^ (i + 1)) := by
      simpa [pow_succ] using
        (summable_geometric_of_lt_one (r := (1 / 6 : ℝ)) (by norm_num) (by norm_num)).mul_right
          (1 / 6 : ℝ)
    have hle : ∀ i : ℕ, (A q N : ℝ) * (1 / (A q (i + (N + 1)) : ℝ)) ≤ (1 / 6 : ℝ) ^ (i + 1) := by
      intro i
      have := hb N hN (i + 1)
      have e : N + (i + 1) = i + (N + 1) := by ring
      rw [e] at this
      exact this
    calc ∑' i, (A q N : ℝ) * (1 / (A q (i + (N + 1)) : ℝ))
        ≤ ∑' i : ℕ, (1 / 6 : ℝ) ^ (i + 1) :=
          Summable.tsum_le_tsum hle (htsum.mul_left _) hg
      _ = 1 / 5 := by
        simp only [pow_succ]
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
  have h4 : 0 < (A q N : ℝ) * tail := by
    rw [htail, ← tsum_mul_left]
    refine (htsum.mul_left _).tsum_pos (fun i => ?_) 0 ?_
    · exact mul_nonneg (hApos _).le (one_div_pos.2 (hApos _)).le
    · exact mul_pos (hApos _) (one_div_pos.2 (hApos _))
  have h5 : (A q N : ℝ) * tail
      = ((c * r.num : ℤ) : ℝ) - ((∑ i ∈ Finset.range (N + 1), A q N / A q i : ℕ) : ℝ) := by
    rw [← h1, ← h2, hX]
    ring
  obtain ⟨z, hz'⟩ : ∃ z : ℤ, (z : ℝ) = (A q N : ℝ) * tail :=
    ⟨c * r.num - ((∑ i ∈ Finset.range (N + 1), A q N / A q i : ℕ) : ℤ), by
      rw [h5, Int.cast_sub, Int.cast_natCast]⟩
  have hz0 : 0 < z := by
    have : (0 : ℝ) < z := by rw [hz']; exact h4
    exact_mod_cast this
  have hz1 : z < 1 := by
    have : (z : ℝ) < 1 := by rw [hz']; linarith
    exact_mod_cast this
  omega

end OMA.Am59

theorem solution : ∀ q : ℕ, 2 ≤ q →
    Irrational (∑' n : ℕ, 1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k))) := by
  intro q hq
  have h := OMA.Am59.irr q hq
  have e : (∑' n : ℕ, 1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k)))
      = ∑' n : ℕ, (1 : ℝ) / (OMA.Am59.A q n : ℝ) :=
    tsum_congr (fun n => OMA.Am59.term_eq q n hq)
  rw [e]
  exact h
