-- Prove2me | solution 1 for CitySieve.square_dependency
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:32:22.828902+00:00
-- url     : https://prove2.me/submissions/a58c3e9a-d580-4951-87e1-58bf27548ea4

import Mathlib
import Definitions.hex_b8.hex_62.Def_CitySieve


namespace CitySieve

theorem exponent_dependency' {ι : Type*} [Fintype ι] {m : ℕ} (v : Fin m → ι → ℕ)
    (hm : Fintype.card ι < m) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ ∀ j, Even (∑ i ∈ S, v i j) := by
  classical
  let w : Fin m → ι → ZMod 2 := fun i j => (v i j : ZMod 2)
  have hli : ¬ LinearIndependent (ZMod 2) w := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, i0, hi0⟩ := hli
  refine ⟨Finset.univ.filter fun i => g i ≠ 0, ⟨i0, by simp [hi0]⟩, fun j => ?_⟩
  have hg1 : ∀ i, g i ≠ 0 → g i = 1 := by
    intro i hi
    have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact this _ hi
  have hj := congrFun hg j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  rw [← ZMod.natCast_eq_zero_iff_even]
  push_cast
  calc _ = ∑ x, g x * w x j := ?_
    _ = 0 := hj
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : g i = 0
  · simp [h]
  · simp [h, hg1 i h, w]

end CitySieve


namespace CitySieve

/-- A nonzero natural number whose factorization exponents are all even is a square. -/
theorem nat_isSquare_of_even_factorization (N : ℕ) (hN : N ≠ 0)
    (h : ∀ p, Even (N.factorization p)) : ∃ r : ℕ, N = r ^ 2 := by
  classical
  let f : ℕ →₀ ℕ := Finsupp.mapRange (fun e => e / 2) (by simp) N.factorization
  have hf : ∀ p ∈ f.support, p.Prime := by
    intro p hp
    have : p ∈ N.factorization.support := by
      by_contra hc
      simp [f, Finsupp.notMem_support_iff.mp hc] at hp
    exact Nat.prime_of_mem_primeFactors (by simpa using this)
  refine ⟨f.prod (· ^ ·), ?_⟩
  apply Nat.eq_of_factorization_eq hN
  · exact pow_ne_zero _ (by
      rw [Finsupp.prod]; exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        pow_ne_zero _ (hf p hp).ne_zero)
  · intro p
    rw [Nat.factorization_pow, Nat.prod_pow_factorization_eq_self hf]
    simp only [Finsupp.smul_apply, smul_eq_mul, f, Finsupp.mapRange_apply]
    obtain ⟨k, hk⟩ := h p
    omega

theorem square_dependency' (n : ℤ) (P : Finset ℕ) {m : ℕ} (x q : Fin m → ℤ)
    (hq : ∀ i, SmoothOver P (q i)) (hrel : ∀ i, x i ^ 2 ≡ q i [ZMOD n])
    (hm : P.card + 1 < m) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ ∃ y : ℤ,
      ∏ i ∈ S, q i = y ^ 2 ∧ (∏ i ∈ S, x i) ^ 2 ≡ y ^ 2 [ZMOD n] := by
  classical
  let v : Fin m → Option P → ℕ := fun i o =>
    match o with
    | none => if q i < 0 then 1 else 0
    | some p => (q i).natAbs.factorization p
  obtain ⟨S, hS, hev⟩ := exponent_dependency' v (by simpa using hm)
  refine ⟨S, hS, ?_⟩
  have hq0 : ∀ i, q i ≠ 0 := fun i => (hq i).1
  -- the absolute value is a square
  have habs : ∃ r : ℕ, (∏ i ∈ S, q i).natAbs = r ^ 2 := by
    apply nat_isSquare_of_even_factorization
    · simp [Finset.prod_eq_zero_iff, hq0]
    · intro p
      rw [show (∏ i ∈ S, q i).natAbs = ∏ i ∈ S, (q i).natAbs from map_prod Int.natAbsHom q S, Nat.factorization_prod (fun i _ => by simpa using hq0 i),
        Finsupp.finsetSum_apply]
      by_cases hp : p ∈ P
      · simpa [v] using hev (some ⟨p, hp⟩)
      · have : ∀ i ∈ S, (q i).natAbs.factorization p = 0 := by
          intro i _
          by_contra hne
          have hmem : p ∈ (q i).natAbs.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
          exact hp ((hq i).2 p hmem)
        rw [Finset.sum_eq_zero this]; exact ⟨0, rfl⟩
  obtain ⟨r, hr⟩ := habs
  -- the sign is positive
  have hsign : 0 < ∏ i ∈ S, q i := by
    have hnone := hev none
    simp only [v] at hnone
    rw [Finset.sum_boole] at hnone
    have : ∏ i ∈ S, q i = (∏ i ∈ S, (if q i < 0 then (-1 : ℤ) else 1)) *
        ∏ i ∈ S, ((q i).natAbs : ℤ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [Int.ofNat_natAbs_of_nonpos h.le]; ring
      · push Not at h; rw [Int.natAbs_of_nonneg h]; ring
    rw [this, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp only [Nat.cast_id] at hnone
    rw [hnone.neg_one_pow, one_mul]
    exact Finset.prod_pos fun i _ => by simpa using hq0 i
  refine ⟨r, ?_, ?_⟩
  · rw [← Int.natAbs_of_nonneg hsign.le, hr]; push_cast; ring
  · have hprod : (∏ i ∈ S, x i) ^ 2 ≡ ∏ i ∈ S, q i [ZMOD n] := by
      rw [← Finset.prod_pow]
      exact Int.ModEq.prod fun i _ => hrel i
    have hy : ∏ i ∈ S, q i = (r : ℤ) ^ 2 := by
      rw [← Int.natAbs_of_nonneg hsign.le, hr]; push_cast; ring
    rw [hy] at hprod; exact hprod

end CitySieve

open CitySieve


theorem solution (n : ℤ) (P : Finset ℕ) {m : ℕ} (x q : Fin m → ℤ)
    (hq : ∀ i, SmoothOver P (q i)) (hrel : ∀ i, x i ^ 2 ≡ q i [ZMOD n])
    (hm : P.card + 1 < m) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ ∃ y : ℤ,
      ∏ i ∈ S, q i = y ^ 2 ∧ (∏ i ∈ S, x i) ^ 2 ≡ y ^ 2 [ZMOD n] := by
  apply CitySieve.square_dependency' <;> assumption
