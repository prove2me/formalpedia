-- Prove2me | solution 1 for A111869.conjecture2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:51:09.266987+00:00
-- url     : https://prove2.me/submissions/ebcf9b9b-3543-4556-80fa-87e4222f781b

import Mathlib.Data.Nat.Choose.Factorization

/-! OEIS A111869. Prime-power thresholds for central binomial coefficients.
The only external mathematical input specific to the problem is mathlib's
Kummer formula for the factorization of a binomial coefficient. -/
namespace A111869Proof
open Nat Finset
variable {p r k n : ℕ}

private theorem carries (hp : p.Prime)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ r → p^i ≤ k % p^i + k % p^i) :
    p^r ∣ k.centralBinom := by
  rw [hp.pow_dvd_iff_le_factorization (centralBinom_ne_zero _),
    centralBinom_eq_two_mul_choose,
    factorization_choose hp (by omega) (show log p (2*k) < log p (2*k)+r+1 by omega),
    show 2*k-k=k by omega]
  have sub : Ico 1 (r+1) ⊆
      {i ∈ Ico 1 (log p (2*k)+r+1) | p^i ≤ k % p^i + k % p^i} := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,h i hl (by omega)⟩
  simpa using card_le_card sub

theorem lower (hp : p.Prime) (hk : 0 < k) (hd : p^r ∣ k.centralBinom) :
    p^r ≤ 2*k := by
  rw [hp.pow_dvd_iff_le_factorization (centralBinom_ne_zero _),
    centralBinom_eq_two_mul_choose] at hd
  exact (Nat.pow_le_pow_right hp.pos hd).trans (pow_factorization_choose_le (by omega))

-- A witness for every nonzero modulus, including composite ones.
theorem predecessor (hn : 0 < n) : n ∣ (n-1).centralBinom := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p r hp hd
  apply carries hp
  intro i hi hir
  have hpi : 1 < p^i := by simpa using Nat.pow_lt_pow_right hp.one_lt (show 0 < i from hi)
  have he := Nat.dvd_iff_mod_eq_zero.mp ((pow_dvd_pow p hir).trans hd)
  have hm : ((n-1) % p^i + 1) % p^i = 0 := by
    rw [Nat.mod_add_mod,Nat.sub_add_cancel hn,he]
  have := Nat.mod_lt (n-1) (show 0 < p^i by omega)
  by_contra! hsmall
  rw [Nat.mod_eq_of_lt (show (n-1) % p^i + 1 < p^i by omega)] at hm
  exact Nat.succ_ne_zero _ hm

theorem odd_witness (hn : Odd n) : n ∣ (n/2+1).centralBinom := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p r hp hd
  apply carries hp
  intro i hi hir
  have hpi : 1 < p^i := by simpa using Nat.pow_lt_pow_right hp.one_lt (show 0 < i from hi)
  have he := Nat.dvd_iff_mod_eq_zero.mp ((pow_dvd_pow p hir).trans hd)
  have eq : n/2+1+(n/2+1) = n+1 := by rw [Nat.odd_iff] at hn; omega
  by_contra! hsmall
  have hh := Nat.add_mod (n/2+1) (n/2+1) (p^i)
  rw [Nat.mod_eq_of_lt hsmall,eq,Nat.add_mod,he,Nat.mod_eq_of_lt hpi,zero_add,
    Nat.mod_eq_of_lt hpi] at hh
  omega

-- In base two all the first r bits must be set if k < 2^r.
private theorem bits (r k : ℕ)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ r → 2^i ≤ k % 2^i + k % 2^i) :
    k % 2^r + 1 = 2^r := by
  induction r with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    specialize ih (fun i hi hr => h i hi (by omega))
    have top := h (r+1) (by omega) le_rfl
    have hm := Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (show r ≤ r+1 by omega))
    have hl := Nat.mod_lt k (show 0 < 2^(r+1) from by exact Nat.pow_pos (by decide))
    rw [pow_succ] at top hm hl ⊢
    rw [Nat.mod_eq_sub_mod (show k % (2^r*2) ≥ 2^r by omega),Nat.mod_eq_of_lt (by omega)] at hm
    omega


theorem binary_lower (hk : 0 < k) (hd : 2^r ∣ k.centralBinom) :
    2^r - 1 ≤ k := by
  by_cases h : k < 2^r
  · have hl : log 2 (2*k) < r+1 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [pow_succ]
      omega
    rw [prime_two.pow_dvd_iff_le_factorization (centralBinom_ne_zero _),
      centralBinom_eq_two_mul_choose,factorization_choose prime_two (by omega) hl,
      show 2*k-k=k by omega] at hd
    have eq := eq_of_subset_of_card_le (filter_subset _ _) ((show #(Ico 1 (r+1)) ≤ r by
      rw [Nat.card_Ico]; omega).trans hd)
    have hs := bits r k (by
      intro i hi hir
      have hm : i ∈ Ico 1 (r+1) := mem_Ico.mpr ⟨hi,by omega⟩
      rw [← eq] at hm
      exact (mem_filter.mp hm).2)
    rw [Nat.mod_eq_of_lt h] at hs
    omega
  · omega

/-- Least positive index for an arbitrary modulus. -/
private theorem exists_index (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ n ∣ k.centralBinom := by
  by_cases h : n = 1
  · exact ⟨1,by decide,by rw [h]; exact one_dvd _⟩
  exact ⟨n-1,by omega,predecessor hn⟩

noncomputable def firstIndex (n : ℕ) : ℕ :=
  if hn : 0 < n then Nat.find (exists_index n hn) else 0

theorem spec (hn : 0 < n) :
    0 < firstIndex n ∧ n ∣ (firstIndex n).centralBinom := by
  rw [firstIndex,dif_pos hn]
  exact Nat.find_spec (exists_index n hn)

theorem minimal (hn : 0 < n) (hk : 0 < k) (hd : n ∣ k.centralBinom) :
    firstIndex n ≤ k := by
  rw [firstIndex,dif_pos hn]
  exact Nat.find_min' (exists_index n hn) ⟨hk,hd⟩

theorem odd_prime_power (hp : p.Prime) (ho : p ≠ 2) (r : ℕ) :
    firstIndex (p^r) = p^r / 2 + 1 := by
  have hn := Nat.pow_pos (n := r) hp.pos
  have odd : Odd (p^r) := (hp.odd_of_ne_two ho).pow
  have hu := minimal hn (show 0 < p^r / 2 + 1 by omega) (odd_witness odd)
  have hl := lower hp (spec hn).1 (spec hn).2
  rw [Nat.odd_iff] at odd
  omega

theorem binary_power (hr : 0 < r) : firstIndex (2^r) = 2^r - 1 := by
  have hn : 1 < 2^r := by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) hr
  have pos : 0 < 2^r := by omega
  exact le_antisymm (minimal pos (by omega) (predecessor pos))
    (binary_lower (spec pos).1 (spec pos).2)

/-- OEIS A111869. Index zero is outside the sequence's domain. -/
noncomputable def a (n : ℕ) := firstIndex (n^2)

theorem odd_prime_powers (hp : p.Prime) (ho : p ≠ 2) (e : ℕ) :
    a (p^e) = (p^(2*e)-1)/2+1 := by
  rw [a,← pow_mul,Nat.mul_comm e 2,odd_prime_power hp ho]
  have h : Odd (p^(2*e)) := (hp.odd_of_ne_two ho).pow
  rw [Nat.odd_iff] at h
  omega

theorem conjecture1 (hp : p.Prime) (ho : p ≠ 2) :
    a p = (p^2-1)/2+1 := by simpa using odd_prime_powers hp ho 1

/-- Any prime-power divisor works, including the largest prime to its full multiplicity. -/
theorem conjecture2 (hn : 0 < n) (hp : p.Prime) (hd : p^r ∣ n) :
    (p^(2*r)-1)/2+1 ≤ a n := by
  have sp := spec (show 0 < n^2 from Nat.pow_pos hn)
  have hpow : p^(2*r) ∣ n^2 := by rw [Nat.mul_comm 2 r,pow_mul]; exact pow_dvd_pow_of_dvd hd _
  have hl := lower hp sp.1 (hpow.trans sp.2)
  unfold a
  omega

theorem conjecture3 (hr : 0 < r) : a (2^r) = 4^r-1 := by
  rw [a,← pow_mul,Nat.mul_comm r 2,pow_mul]
  have h := binary_power (show 0 < 2*r by omega)
  rw [pow_mul] at h
  exact h

theorem divisor_lower (hn : 0 < n) (hd : p^r ∣ n) :
    a (p^r) ≤ a n := by
  have sp := spec (show 0 < n^2 from Nat.pow_pos hn)
  have he := Nat.pos_of_dvd_of_pos hd hn
  exact minimal (Nat.pow_pos he) sp.1 ((pow_dvd_pow_of_dvd hd 2).trans sp.2)

theorem example96 : a 96 = 1023 := by
  have lo := divisor_lower (n := 96) (p := 2) (r := 5) (by decide) (by decide)
  rw [conjecture3 (by decide : 0 < 5)] at lo
  apply le_antisymm _ lo
  have div2 : 2^10 ∣ centralBinom 1023 := predecessor (n := 2^10) (by decide)
  have div3 : 3^2 ∣ centralBinom 1023 := by
    have h : 3^3 ∣ centralBinom 1023 := by
      rw [prime_three.pow_dvd_iff_le_factorization (centralBinom_ne_zero _),
        centralBinom_eq_two_mul_choose,
        factorization_choose prime_three (by decide) (show log 3 (2*1023) < 8 by decide)]
      decide
    exact (by decide : 3^2 ∣ 3^3).trans h
  exact minimal (by decide : 0 < 96^2) (by decide : 0 < 1023)
    ((by decide : Nat.Coprime (2^10) (3^2)).mul_dvd_of_dvd_of_dvd div2 div3)

end A111869Proof

theorem A111869Proof.toLeast {n v : ℕ} (hn : 0 < n) (h : A111869Proof.firstIndex n = v) :
    IsLeast {k : ℕ | 0 < k ∧ n ∣ k.centralBinom} v := by
  subst h
  exact ⟨A111869Proof.spec hn, fun k hk => A111869Proof.minimal hn hk.1 hk.2⟩

theorem A111869Proof.toLeastA {m v : ℕ} (hm : 0 < m) (h : A111869Proof.a m = v) :
    IsLeast {k : ℕ | 0 < k ∧ m ^ 2 ∣ k.centralBinom} v :=
  A111869Proof.toLeast (Nat.pow_pos hm) h

theorem solution (n p r k : ℕ) (hn : 0 < n) (hp : p.Prime) (hd : p ^ r ∣ n) (hk : 0 < k)
    (h : n ^ 2 ∣ k.centralBinom) :
    (p ^ (2 * r) - 1) / 2 + 1 ≤ k :=by
  have hs : 0 < A111869Proof.firstIndex (n ^ 2) := (A111869Proof.spec (Nat.pow_pos hn)).1
  have hl := A111869Proof.conjecture2 hn hp hd
  have hm := A111869Proof.minimal (Nat.pow_pos hn) hk h
  unfold A111869Proof.a at hl
  omega
