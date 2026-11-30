-- Prove2me | solution 1 for CarrySpreadAbstract.carry_spread
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T02:41:52.474275+00:00
-- url     : https://prove2.me/submissions/e871ccda-f836-4c5f-8b9f-d33afde8a151

import Mathlib

/-!
# The carry-spread inequality

Let `0 < A < D` be coprime integers and `b = [b₀, …, b_{k-1}]` a list of `k ≥ 2` integers, not all
equal. Put `S = Σ_j A^(k-1-j) D^j` and `N(b) = Σ_j A^(k-1-j) D^j b_j`. Main result
(`carry_spread`): if `S ∣ N(b)`, then `max b - min b ≥ D + A`; in the statement this reads
`D + A ≤ M - m` for any bounds `m ≤ b_j ≤ M`.

Proof (rotation carries). Let `N_i` be the weighted sum of the `i`-th cyclic rotation of `b`.
Then `D N_{i+1} = A N_i + (D^k - A^k) b_i = A N_i + (D - A) S b_i`. Since `S ≡ A^(k-1) (mod D)`,
`S` is coprime to `D`, so `S ∣ N_i` for every `i`; write `N_i = S j_i`. The carries satisfy
`D j_{i+1} = A j_i + (D - A) b_i`, hence `j_{i+1} ≡ j_i (mod D - A)` (as `A` is coprime to
`D - A`), and they are not all equal (otherwise `b` would be constant). At an entry into the
maximal carry `J` from a smaller one (which is then `≤ J - (D - A)`) the recurrence gives a digit
`≥ J + A`; at an entry into the minimal carry `j` a digit `≤ j - A`; and `J - j ≥ D - A`.
So the digits spread by at least `(D - A) + 2A = D + A`.

It is used for one-swap arrangements of frozen-gap words; the rotation-carry method follows Mahler (rStation 4, v1) and K. Knight, "Collatz high cycles do not
exist", Discrete Mathematics (2026).
-/

namespace CarrySpreadAbstract

/-- The weighted numerator `H [c₀, …, c_{k-1}] = Σ_j A^(k-1-j) D^j c_j`, by recursion. -/
def H (A D : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => A ^ xs.length * x + D * H A D xs

theorem H_append (A D : ℤ) (u v : List ℤ) :
    H A D (u ++ v) = A ^ v.length * H A D u + D ^ u.length * H A D v := by
  induction u with
  | nil => simp [H]
  | cons x u ih =>
    simp only [List.cons_append, H, List.length_append, List.length_cons, ih]
    ring

theorem H_single (A D x : ℤ) : H A D [x] = x := by simp [H]

theorem sum_succ (A D : ℤ) (f : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), A ^ (k + 1 - 1 - j) * D ^ j * f j =
      A ^ k * f 0 + D * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j * f (j + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, pow_succ]
    ring

theorem S_succ (A D : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), A ^ (k + 1 - 1 - j) * D ^ j =
      A ^ k + D * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, pow_succ]
    ring

theorem H_map_range (A D : ℤ) (f : ℕ → ℤ) (k : ℕ) :
    H A D ((List.range k).map f) = ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j * f j := by
  induction k generalizing f with
  | zero => simp [H]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, H, List.length_map,
      List.length_range, ih, sum_succ]
    rfl

/-- `(D - A) S_k = D^k - A^k`. -/
theorem geom (A D : ℤ) (k : ℕ) :
    (D - A) * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * D ^ j = D ^ k - A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [S_succ]
    linear_combination D * ih

/-- A sequence of period `k` is determined by its values below `k`. -/
theorem per_mod (f : ℕ → ℤ) (k : ℕ) (hper : ∀ i, f (i + k) = f i) (i : ℕ) : f i = f (i % k) := by
  have h : ∀ t r, f (r + t * k) = f r := by
    intro t r
    induction t with
    | zero => simp
    | succ t ih => rw [show r + (t + 1) * k = r + t * k + k by ring, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div i k]
  rw [mul_comm, h]

/-- A periodic sequence that takes the value `c₀` but is not constant enters `c₀` from a
different value. -/
theorem entry (j : ℕ → ℤ) (k : ℕ) (hk : 0 < k) (hper : ∀ i, j (i + k) = j i) (c₀ : ℤ) (i₀ : ℕ)
    (h₀ : j i₀ = c₀) (hne : ∃ i, j i ≠ c₀) : ∃ i, j (i + 1) = c₀ ∧ j i ≠ c₀ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, hi⟩ := hne
  have hpt : ∀ t, j (i₀ + t * k) = c₀ := by
    intro t
    induction t with
    | zero => simpa using h₀
    | succ t ih => rw [show i₀ + (t + 1) * k = i₀ + t * k + k by ring, hper, ih]
  obtain ⟨p, hpdef⟩ : ∃ p, p = i₀ + i * k := ⟨_, rfl⟩
  have hp : j p = c₀ := by rw [hpdef]; exact hpt i
  have hip : i ≤ p := by
    have := Nat.le_mul_of_pos_right i hk
    omega
  have back : ∀ s, s ≤ p → j (p - s) = c₀ := by
    intro s
    induction s with
    | zero => intro _; simpa using hp
    | succ s ih =>
      intro hs
      apply hcon
      rw [show p - (s + 1) + 1 = p - s by omega]
      exact ih (by omega)
  have := back (p - i) (by omega)
  rw [show p - (p - i) = i by omega] at this
  exact hi this

/-- **Carry-spread inequality.** -/
theorem carry_spread (A D : ℤ) (b : List ℤ) (m M : ℤ) (hA : 0 < A) (hAD : A < D)
    (hcop : IsCoprime A D) (hk : 2 ≤ b.length) (hne : ∃ x ∈ b, ∃ y ∈ b, x ≠ y)
    (hm : ∀ x ∈ b, m ≤ x) (hM : ∀ x ∈ b, x ≤ M)
    (hdiv : (∑ j ∈ Finset.range b.length, A ^ (b.length - 1 - j) * D ^ j) ∣
            (∑ j ∈ Finset.range b.length, A ^ (b.length - 1 - j) * D ^ j * b.getD j 0)) :
    D + A ≤ M - m := by
  have hD : 0 < D := by linarith
  have hδ : 0 < D - A := by linarith
  obtain ⟨k, hkdef⟩ : ∃ k, b.length = k := ⟨_, rfl⟩
  rw [hkdef] at hdiv hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  -- digits, extended periodically
  obtain ⟨bf, hbf⟩ : ∃ bf : ℕ → ℤ, ∀ i, bf i = b.getD (i % (k' + 1)) 0 := ⟨_, fun _ => rfl⟩
  have hbper : ∀ i, bf (i + (k' + 1)) = bf i := by
    intro i; rw [hbf, hbf, Nat.add_mod_right]
  have hbmem : ∀ i, bf i ∈ b := by
    intro i
    rw [hbf, List.getD_eq_getElem _ _ (by rw [hkdef]; exact Nat.mod_lt _ (by omega))]
    exact List.getElem_mem _
  -- cyclic rotations and the scale `S`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → List ℤ, ∀ i, c i = (List.range (k' + 1)).map (fun t => bf (i + t)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = ∑ j ∈ Finset.range (k' + 1), A ^ (k' + 1 - 1 - j) * D ^ j :=
    ⟨_, rfl⟩
  have hgeom : (D - A) * S = D ^ (k' + 1) - A ^ (k' + 1) := by rw [hS]; exact geom A D (k' + 1)
  have hS' : S = A ^ k' + D * ∑ j ∈ Finset.range k', A ^ (k' - 1 - j) * D ^ j := by
    rw [hS]; exact S_succ A D k'
  have hS0 : 0 ≤ ∑ j ∈ Finset.range k', A ^ (k' - 1 - j) * D ^ j :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have hSpos : 0 < S := by rw [hS']; positivity
  have hSD : IsCoprime S D := by
    obtain ⟨u, v, huv⟩ := (hcop.pow_left (m := k')).symm
    refine ⟨v, u - v * ∑ j ∈ Finset.range k', A ^ (k' - 1 - j) * D ^ j, ?_⟩
    rw [hS']
    linear_combination huv
  have hN0 : H A D (c 0) =
      ∑ j ∈ Finset.range (k' + 1), A ^ (k' + 1 - 1 - j) * D ^ j * b.getD j 0 := by
    rw [hc, H_map_range]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [hbf, zero_add, Nat.mod_eq_of_lt ht]
  -- the rotation identity
  have hrot : ∀ i, D * H A D (c (i + 1)) = A * H A D (c i) + (D - A) * S * bf i := by
    intro i
    have e1 : c i = bf i :: (List.range k').map (fun t => bf (i + 1 + t)) := by
      rw [hc, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply]
      rw [show i + Nat.succ t = i + 1 + t by omega]
    have e2 : c (i + 1) = (List.range k').map (fun t => bf (i + 1 + t)) ++ [bf i] := by
      rw [hc, List.range_succ, List.map_append, List.map_singleton,
        show i + 1 + k' = i + (k' + 1) by omega, hbper]
    rw [e1, e2, H_append, H_single]
    simp only [H, List.length_map, List.length_range, List.length_singleton]
    linear_combination (-bf i) * hgeom
  -- divisibility survives every rotation
  have hdivall : ∀ i, S ∣ H A D (c i) := by
    intro i
    induction i with
    | zero => rw [hN0, hS]; exact hdiv
    | succ i ih =>
      apply hSD.dvd_of_dvd_mul_left
      rw [hrot]
      exact dvd_add (dvd_mul_of_dvd_right ih _) ⟨(D - A) * bf i, by ring⟩
  -- integral carries
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℤ, ∀ i, H A D (c i) = S * j i :=
    ⟨fun i => H A D (c i) / S, fun i => (Int.mul_ediv_cancel' (hdivall i)).symm⟩
  have hrec : ∀ i, D * j (i + 1) = A * j i + (D - A) * bf i := by
    intro i
    have h := hrot i
    rw [hj, hj] at h
    apply mul_left_cancel₀ hSpos.ne'
    linear_combination h
  have hjper : ∀ i, j (i + (k' + 1)) = j i := by
    intro i
    have hci : c (i + (k' + 1)) = c i := by
      rw [hc, hc]
      apply List.map_congr_left
      intro t _
      rw [show i + (k' + 1) + t = (i + t) + (k' + 1) by ring, hbper]
    have h2 := hj (i + (k' + 1))
    rw [hci, hj i] at h2
    exact (mul_left_cancel₀ hSpos.ne' h2).symm
  -- all carries are congruent modulo `D - A`
  have hAδ : IsCoprime (D - A) A := by
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨v, u + v, by linear_combination huv⟩
  have hcong : ∀ i, (D - A) ∣ j i - j 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : (D - A) ∣ A * (j (i + 1) - j i) := ⟨bf i - j (i + 1), by linear_combination hrec i⟩
      have h2 := hAδ.dvd_of_dvd_mul_left h1
      have h3 := dvd_add h2 ih
      rwa [show j (i + 1) - j i + (j i - j 0) = j (i + 1) - j 0 by ring] at h3
  have hcong2 : ∀ i i', (D - A) ∣ j i - j i' := by
    intro i i'
    have := dvd_sub (hcong i) (hcong i')
    rwa [show j i - j 0 - (j i' - j 0) = j i - j i' by ring] at this
  -- the carries are not constant
  have hnc : ¬ ∀ i, j i = j 0 := by
    intro hall
    have hb : ∀ i, bf i = j 0 := by
      intro i
      have h := hrec i
      rw [hall (i + 1), hall i] at h
      have h' : (D - A) * (bf i - j 0) = 0 := by linear_combination (-1 : ℤ) * h
      rcases mul_eq_zero.mp h' with h0 | h0
      · linarith
      · linarith
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    obtain ⟨ix, hix, hx'⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨iy, hiy, hy'⟩ := List.mem_iff_getElem.mp hy
    have ex : bf ix = x := by
      rw [hbf, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ hix, hx']
    have ey : bf iy = y := by
      rw [hbf, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ hiy, hy']
    exact hxy (by rw [← ex, ← ey, hb ix, hb iy])
  -- extreme carries
  obtain ⟨iM, _, hmax⟩ := Finset.exists_max_image (Finset.range (k' + 1)) j ⟨0, by simp⟩
  obtain ⟨im, _, hmin⟩ := Finset.exists_min_image (Finset.range (k' + 1)) j ⟨0, by simp⟩
  have hle : ∀ i, j i ≤ j iM := fun i => by
    rw [per_mod j (k' + 1) hjper i]
    exact hmax _ (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hge : ∀ i, j im ≤ j i := fun i => by
    rw [per_mod j (k' + 1) hjper i]
    exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hneM : ∃ i, j i ≠ j iM := by
    by_contra h
    push_neg at h
    exact hnc (fun i => by rw [h i, h 0])
  have hnem : ∃ i, j i ≠ j im := by
    by_contra h
    push_neg at h
    exact hnc (fun i => by rw [h i, h 0])
  obtain ⟨i1, hi1, hi1'⟩ := entry j (k' + 1) (by omega) hjper (j iM) iM rfl hneM
  obtain ⟨i2, hi2, hi2'⟩ := entry j (k' + 1) (by omega) hjper (j im) im rfl hnem
  have gap1 : j i1 + (D - A) ≤ j iM := by
    have hpos : 0 < j iM - j i1 := by
      have := hle i1
      have : j i1 ≠ j iM := hi1'
      omega
    have := Int.le_of_dvd hpos (hcong2 iM i1)
    linarith
  have gap2 : j im + (D - A) ≤ j i2 := by
    have hpos : 0 < j i2 - j im := by
      have := hge i2
      have : j i2 ≠ j im := hi2'
      omega
    have := Int.le_of_dvd hpos (hcong2 i2 im)
    linarith
  have gap3 : j im + (D - A) ≤ j iM := by
    have hne3 : j iM ≠ j im := by
      intro h
      obtain ⟨i, hi⟩ := hneM
      exact hi (le_antisymm (hle i) (by rw [h]; exact hge i))
    have hpos : 0 < j iM - j im := by
      have := hge iM
      omega
    have := Int.le_of_dvd hpos (hcong2 iM im)
    linarith
  -- digits at the two entries
  have hb1 : j iM + A ≤ bf i1 := by
    have e : (D - A) * bf i1 = D * j iM - A * j i1 := by rw [← hi1]; linarith [hrec i1]
    have h1 := mul_le_mul_of_nonneg_left gap1 hA.le
    have h2 : (D - A) * (j iM + A) ≤ (D - A) * bf i1 := by rw [e]; nlinarith
    exact le_of_mul_le_mul_left h2 hδ
  have hb2 : bf i2 ≤ j im - A := by
    have e : (D - A) * bf i2 = D * j im - A * j i2 := by rw [← hi2]; linarith [hrec i2]
    have h1 := mul_le_mul_of_nonneg_left gap2 hA.le
    have h2 : (D - A) * bf i2 ≤ (D - A) * (j im - A) := by rw [e]; nlinarith
    exact le_of_mul_le_mul_left h2 hδ
  have h3 := hM _ (hbmem i1)
  have h4 := hm _ (hbmem i2)
  linarith

/-- The hypotheses are satisfiable: `A = 3`, `D = 4`, `b = [15, 1]` has `S = 7 ∣ 49 = N(b)`. -/
theorem carry_spread_example :
    IsCoprime (3 : ℤ) 4 ∧
      (∑ j ∈ Finset.range [(15 : ℤ), 1].length, (3 : ℤ) ^ ([(15 : ℤ), 1].length - 1 - j) * 4 ^ j) ∣
        (∑ j ∈ Finset.range [(15 : ℤ), 1].length,
          (3 : ℤ) ^ ([(15 : ℤ), 1].length - 1 - j) * 4 ^ j * [(15 : ℤ), 1].getD j 0) := by
  refine ⟨⟨-1, 1, by norm_num⟩, ?_⟩
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

end CarrySpreadAbstract

theorem solution (A D : ℤ) (b : List ℤ) (m M : ℤ) (hA : 0 < A) (hAD : A < D)
    (hcop : IsCoprime A D) (hk : 2 ≤ b.length) (hne : ∃ x ∈ b, ∃ y ∈ b, x ≠ y)
    (hm : ∀ x ∈ b, m ≤ x) (hM : ∀ x ∈ b, x ≤ M)
    (hdiv : (∑ j ∈ Finset.range b.length, A ^ (b.length - 1 - j) * D ^ j) ∣
            (∑ j ∈ Finset.range b.length, A ^ (b.length - 1 - j) * D ^ j * b.getD j 0)) :
    D + A ≤ M - m :=
  CarrySpreadAbstract.carry_spread A D b m M hA hAD hcop hk hne hm hM hdiv
