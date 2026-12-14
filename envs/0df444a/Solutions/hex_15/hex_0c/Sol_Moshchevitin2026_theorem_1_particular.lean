-- Prove2me | solution 1 for Moshchevitin2026.theorem_1_particular
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:30:47.42303+00:00
-- url     : https://prove2.me/submissions/ed155f2e-7e49-4dd5-a388-50ab2a958da8

import Definitions.hex_22.hex_94.Def_Moshchevitin2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Moshchevitin2026

theorem nd_nonneg (x : ℝ) : 0 ≤ nd x := abs_nonneg _

theorem nd_le_half (x : ℝ) : nd x ≤ 1 / 2 := abs_sub_round x

theorem nd_le (x : ℝ) (z : ℤ) : nd x ≤ |x - z| := round_le x z

theorem nd_add_int (x : ℝ) (n : ℤ) : nd (x + n) = nd x := by
  apply le_antisymm
  · have := nd_le (x + n) (round x + n)
    rw [Int.cast_add, add_sub_add_right_eq_sub] at this
    exact this
  · have := nd_le x (round (x + n) - n)
    rw [Int.cast_sub, sub_sub_eq_add_sub] at this
    exact this

theorem nd_triangle (x z : ℝ) : nd x ≤ nd z + |x - z| := by
  have h1 := nd_le x (round z)
  have h2 : |x - round z| ≤ |x - z| + |z - round z| := by
    have := abs_sub_le x z (round z)
    linarith
  unfold nd at *
  linarith

theorem nd_neg (x : ℝ) : nd (-x) = nd x := by
  apply le_antisymm
  · have := nd_le (-x) (-round x)
    rw [Int.cast_neg, ← neg_sub', abs_neg] at this
    exact this
  · have := nd_le x (-round (-x))
    rw [Int.cast_neg, sub_neg_eq_add] at this
    unfold nd
    rw [show -x - (round (-x) : ℝ) = -(x + round (-x)) by ring, abs_neg]
    exact this

theorem nd_lipschitz (x z : ℝ) : |nd x - nd z| ≤ |x - z| := by
  rw [abs_le]
  constructor
  · have := nd_triangle z x
    rw [abs_sub_comm] at this
    linarith
  · have := nd_triangle x z
    linarith

theorem nd_continuous : Continuous nd := by
  have : LipschitzWith 1 nd := LipschitzWith.of_dist_le_mul fun x z => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact nd_lipschitz x z
  exact this.continuous

theorem lemma_1 (E T : ℕ) (hE : 0 < E) (hT : 0 < T) (a : ℤ) (y : ℝ) :
    normD E y * (nd ((a : ℝ) / T) - normD E y / ((E * T : ℕ) : ℝ)) ≤
      normD (E * T) y * nd ((a : ℝ) / T + y / ((E * T : ℕ) : ℝ)) := by
  have hEr : (0 : ℝ) < E := by exact_mod_cast hE
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set D : ℝ := ((E * T : ℕ) : ℝ) with hD
  have hDe : D = (E : ℝ) * T := by rw [hD]; push_cast; ring
  have hDp : 0 < D := by rw [hDe]; positivity
  set m : ℤ := round (y / D) with hm
  set u : ℝ := y / D - m with hu
  have hy : y / D = u + m := by rw [hu]; ring
  have hnD : normD (E * T) y = D * |u| := by
    unfold normD nd
    rw [← hD]
  have hyE : y / E = T * u + ((T * m : ℤ) : ℝ) := by
    have : y / E = T * (y / D) := by rw [hDe]; field_simp
    rw [this, hy]; push_cast; ring
  set z : ℝ := nd (T * u) / T with hz
  have hnE : normD E y = D * z := by
    unfold normD
    rw [hyE, nd_add_int, hz, hDe]
    field_simp
  have hz0 : 0 ≤ z := div_nonneg (nd_nonneg _) hTr.le
  have hzu : z ≤ |u| := by
    rw [hz, div_le_iff₀ hTr]
    have := nd_le (T * u) 0
    rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos hTr] at this
    linarith
  set θ : ℝ := nd ((a : ℝ) / T + u) with hθ
  have hθ' : nd ((a : ℝ) / T + y / D) = θ := by
    rw [hy, ← add_assoc, nd_add_int]
  have htri : nd ((a : ℝ) / T) ≤ θ + |u| := by
    have := nd_triangle ((a : ℝ) / T) ((a : ℝ) / T + u)
    rwa [sub_add_cancel_left, abs_neg] at this
  have hθz : z ≤ θ := by
    rw [hz, div_le_iff₀ hTr, hθ]
    set n : ℤ := round ((a : ℝ) / T + u)
    have h1 := nd_le (T * u) (n * T - a)
    have h2 : |T * u - ((n * T - a : ℤ) : ℝ)| = T * |(a : ℝ) / T + u - n| := by
      rw [← abs_of_pos hTr, ← abs_mul, abs_of_pos hTr]
      congr 1
      push_cast
      field_simp
      ring
    rw [h2] at h1
    unfold nd at h1 ⊢
    linarith
  rw [hnE, hnD, hθ']
  have hzD : D * z / D = z := by field_simp
  rw [hzD]
  have key : z * (nd ((a : ℝ) / T) - z) ≤ |u| * θ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hzu) (sub_nonneg.2 hθz)]
  nlinarith [key]

theorem Dseq_of_nonpos (b : ℕ) (j : ℤ) (hj : j ≤ 0) : Dseq b j = 1 := by
  simp [Dseq, hj]

theorem Dseq_succ (b : ℕ) (n : ℕ) : Dseq b ((n : ℤ) + 1) = b ^ (n + 1).factorial := by
  have h : ¬ ((n : ℤ) + 1 ≤ 0) := by omega
  simp only [Dseq, h, if_false]
  congr 2

theorem Dseq_pos (b : ℕ) (hb : 2 ≤ b) (j : ℤ) : 0 < Dseq b j := by
  unfold Dseq
  split_ifs
  · exact Nat.one_pos
  · exact pow_pos (lt_of_lt_of_le (by norm_num) hb) _

theorem eq_9 (b : ℕ) (hb : 2 ≤ b) (he : Even b) (j : ℤ) (hj : 1 ≤ j) :
    ∃ T : ℕ, Dseq b j = Dseq b (j - 1) * T ∧ 2 * Dseq b (j - 2) ∣ T := by
  have _hb2 : 2 ≤ b := hb
  obtain ⟨c, hc⟩ := he
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
  rw [Dseq_succ]
  rcases n with _ | _ | n
  · refine ⟨b, ?_, ?_⟩
    · rw [Dseq_of_nonpos b _ (by omega)]; simp
    · rw [Dseq_of_nonpos b _ (by omega)]; exact ⟨c, by omega⟩
  · refine ⟨b, ?_, ?_⟩
    · rw [show ((1 : ℕ) : ℤ) + 1 - 1 = (0 : ℕ) + 1 by norm_num, Dseq_succ]
      simp [Nat.factorial, pow_two]
    · rw [Dseq_of_nonpos b _ (by omega)]; exact ⟨c, by omega⟩
  · have e1 : ((n + 2 : ℕ) : ℤ) + 1 - 1 = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    have e2 : ((n + 2 : ℕ) : ℤ) + 1 - 2 = (n : ℤ) + 1 := by push_cast; ring
    rw [e1, e2, Dseq_succ, Dseq_succ]
    have hle : (n + 2).factorial ≤ (n + 3).factorial := Nat.factorial_le (by omega)
    refine ⟨b ^ ((n + 3).factorial - (n + 2).factorial), ?_, ?_⟩
    · rw [← pow_add, Nat.add_sub_cancel' hle]
    · have hf : (n + 1).factorial + 1 ≤ (n + 3).factorial - (n + 2).factorial := by
        have h3 : (n + 3).factorial = (n + 3) * (n + 2).factorial := Nat.factorial_succ _
        have h2 : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ _
        have hp : 1 ≤ (n + 1).factorial := Nat.factorial_pos _
        rw [h3, h2]
        have : (n + 3) * ((n + 2) * (n + 1).factorial) - (n + 2) * (n + 1).factorial =
            (n + 2) * ((n + 2) * (n + 1).factorial) := by
          rw [show (n + 3) * ((n + 2) * (n + 1).factorial) =
            (n + 2) * ((n + 2) * (n + 1).factorial) + (n + 2) * (n + 1).factorial by ring]
          omega
        rw [this]
        nlinarith
      calc 2 * b ^ (n + 1).factorial ∣ b * b ^ (n + 1).factorial :=
            mul_dvd_mul_right ⟨c, by omega⟩ _
        _ = b ^ ((n + 1).factorial + 1) := by ring
        _ ∣ _ := pow_dvd_pow b hf

theorem eq_10 (b : ℕ) (hb : 2 ≤ b) :
    lam b 1 = 1 / b ∧ lam b 2 = 1 / b ∧ ∀ j : ℤ, 3 ≤ j → lam b j ≤ (b : ℝ) ^ (-j) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold lam
    rw [Dseq_of_nonpos b _ (by norm_num), Dseq_of_nonpos b _ (by norm_num),
      show (1 : ℤ) = ((0 : ℕ) : ℤ) + 1 by norm_num, Dseq_succ]
    simp
  · unfold lam
    rw [show (2 : ℤ) - 1 = ((0 : ℕ) : ℤ) + 1 by norm_num, Dseq_succ,
      Dseq_of_nonpos b _ (by norm_num), show (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 by norm_num, Dseq_succ]
    simp [Nat.factorial]
    field_simp
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) + 3 := ⟨(j - 3).toNat, by omega⟩
    unfold lam
    rw [show (k : ℤ) + 3 - 1 = ((k + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      show (k : ℤ) + 3 - 2 = ((k : ℕ) : ℤ) + 1 by ring,
      show (k : ℤ) + 3 = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring,
      Dseq_succ, Dseq_succ, Dseq_succ]
    rw [show -(((k + 2 : ℕ) : ℤ) + 1) = -((k + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
    have hf : (k + 2).factorial + (k + 1).factorial + (k + 3) ≤ (k + 3).factorial := by
      have h3 : (k + 3).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ _
      have h2 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ _
      have hp : 1 ≤ (k + 1).factorial := Nat.factorial_pos _
      rw [h3, h2]
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    push_cast
    rw [← pow_add, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hb1 (by omega)

theorem xi_succ_succ (b : ℕ) (n : ℕ) :
    xi b ((n : ℤ) + 1) = xi b ((n : ℤ) - 1) + 1 / (Dseq b ((n : ℤ) + 1) : ℝ) := by
  unfold xi
  rw [show ((n : ℤ) + 1 + 1).toNat = n + 2 by omega, show ((n : ℤ) - 1 + 1).toNat = n by omega]
  rfl

theorem Dseq_even (b : ℕ) (he : Even b) (n : ℕ) : Even (Dseq b ((n : ℤ) + 1)) := by
  rw [Dseq_succ]
  exact he.pow_of_ne_zero (Nat.factorial_pos _).ne'

/-- `D_{n-1} ξ_{n-1}` is an integer, `0` for `n ≤ 1` and odd for `n ≥ 2`. -/
theorem Dxi_int (b : ℕ) (hb : 2 ≤ b) (he : Even b) (n : ℕ) :
    ∃ N : ℤ, (Dseq b ((n : ℤ) - 1) : ℝ) * xiN b n = N ∧ (2 ≤ n → Odd N) ∧ (n ≤ 1 → N = 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · exact ⟨0, by simp [xiN], by omega, fun _ => rfl⟩
    · exact ⟨0, by simp [xiN], by omega, fun _ => rfl⟩
    · obtain ⟨N, hN, hodd, hz⟩ := ih n (by omega)
      obtain ⟨T, hT, hdvd⟩ := eq_9 b hb he ((n : ℤ) + 1) (by omega)
      rw [show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring] at hdvd
      rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring] at hT
      obtain ⟨c, hc⟩ := hdvd
      obtain ⟨T', hT'⟩ : ∃ T' : ℕ, Dseq b (n : ℤ) = Dseq b ((n : ℤ) - 1) * T' := by
        rcases n with _ | n
        · exact ⟨1, by rw [Dseq_of_nonpos b _ (by norm_num), Dseq_of_nonpos b _ (by norm_num)]⟩
        · obtain ⟨T2, hT2, -⟩ := eq_9 b hb he ((n : ℤ) + 1) (by omega)
          refine ⟨T2, ?_⟩
          rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, hT2]
      refine ⟨2 * (T' * c * Dseq b ((n : ℤ) - 1)) * N + 1, ?_, fun _ => ?_, by omega⟩
      · have hx : xiN b (n + 2) = xiN b n + 1 / (Dseq b ((n : ℤ) + 1) : ℝ) := rfl
        rw [show ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 by push_cast; ring, hx, mul_add,
          mul_one_div_cancel (by exact_mod_cast (Dseq_pos b hb _).ne'), hT, hT', hc]
        push_cast
        rw [← hN]
        ring
      · exact ⟨(T' * c * Dseq b ((n : ℤ) - 1)) * N, by ring⟩

theorem lemma_2 (b : ℕ) (hb : 2 ≤ b) (he : Even b) (j : ℤ) (hj : -1 ≤ j) (y : ℝ)
    (hy : ∃ m : ℤ, y = m + 1 / 2) :
    (∃ m : ℤ, Odd m ∧ (m : ℝ) = 2 * Dseq b j * (xi b j * y - 1 / 2)) ∧
      1 / (2 * (Dseq b j : ℝ)) ≤ xseq b j y := by
  obtain ⟨m', rfl⟩ := hy
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) - 1 := ⟨(j + 1).toNat, by omega⟩
  have hxi : xi b ((n : ℤ) - 1) = xiN b n := by
    unfold xi; rw [show ((n : ℤ) - 1 + 1).toNat = n by omega]
  obtain ⟨N, hN, hodd, hz⟩ := Dxi_int b hb he n
  have hD : (0 : ℝ) < Dseq b ((n : ℤ) - 1) := by exact_mod_cast Dseq_pos b hb _
  have hmodd : Odd (N * (2 * m' + 1) - (Dseq b ((n : ℤ) - 1) : ℤ)) := by
    by_cases h2 : 2 ≤ n
    · have hev : Even (Dseq b ((n : ℤ) - 1)) := by
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
        rw [show ((k + 2 : ℕ) : ℤ) - 1 = (k : ℤ) + 1 by push_cast; ring]
        exact Dseq_even b he k
      have h1 : Odd (N * (2 * m' + 1)) := (hodd h2).mul ⟨m', rfl⟩
      exact h1.sub_even (by exact_mod_cast hev)
    · rw [hz (by omega), Dseq_of_nonpos b _ (by omega)]
      exact ⟨-1, by ring⟩
  refine ⟨⟨_, hmodd, ?_⟩, ?_⟩
  · rw [hxi]
    push_cast
    rw [← hN]
    ring
  · unfold xseq nd
    rw [hxi]
    set D : ℝ := (Dseq b ((n : ℤ) - 1) : ℝ)
    set M : ℤ := N * (2 * m' + 1) - (Dseq b ((n : ℤ) - 1) : ℤ)
    have hM : xiN b n * ((m' : ℝ) + 1 / 2) - 1 / 2 = (M : ℝ) / (2 * D) := by
      have : (M : ℝ) = N * (2 * m' + 1) - D := by simp [M, D]
      rw [this, ← hN]
      field_simp
    rw [hM]
    set k : ℤ := round ((M : ℝ) / (2 * D))
    have hne : M - 2 * (Dseq b ((n : ℤ) - 1) : ℤ) * k ≠ 0 := by
      intro h
      have : Odd (M - 2 * (Dseq b ((n : ℤ) - 1) : ℤ) * k) :=
        hmodd.sub_even ⟨(Dseq b ((n : ℤ) - 1) : ℤ) * k, by ring⟩
      rw [h] at this
      exact absurd this (by decide)
    have h1 : (1 : ℝ) ≤ |((M - 2 * (Dseq b ((n : ℤ) - 1) : ℤ) * k : ℤ) : ℝ)| := by
      have := Int.one_le_abs hne
      exact_mod_cast this
    have h2 : (M : ℝ) / (2 * D) - k = ((M - 2 * (Dseq b ((n : ℤ) - 1) : ℤ) * k : ℤ) : ℝ) / (2 * D) := by
      have hD2 : (2 * D) ≠ 0 := by positivity
      rw [eq_div_iff hD2, sub_mul, div_mul_cancel₀ _ hD2]
      simp only [D]
      push_cast
      ring
    rw [h2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * D)]
    exact div_le_div_of_nonneg_right h1 (by positivity)

theorem normD_nonneg (D : ℕ) (y : ℝ) : 0 ≤ normD D y :=
  mul_nonneg (Nat.cast_nonneg _) (nd_nonneg _)

theorem normD_le (D : ℕ) (y : ℝ) : normD D y ≤ (D : ℝ) / 2 := by
  unfold normD
  have := nd_le_half (y / D)
  have h0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith

theorem xseq_nonneg (b : ℕ) (j : ℤ) (y : ℝ) : 0 ≤ xseq b j y := nd_nonneg _

theorem Pseq_nonneg (b : ℕ) (j : ℤ) (y : ℝ) : 0 ≤ Pseq b j y :=
  mul_nonneg (mul_nonneg (normD_nonneg _ _) (xseq_nonneg _ _ _)) (xseq_nonneg _ _ _)

theorem lemma_3 (b : ℕ) (hb : 2 ≤ b) (he : Even b) (j : ℤ) (hj : 1 ≤ j) (y : ℝ)
    (hy : ∃ m : ℤ, y = m + 1 / 2) :
    (1 - lam b j) * Pseq b (j - 1) y ≤ Pseq b j y := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
  obtain ⟨T, hT, c, hc⟩ := eq_9 b hb he ((n : ℤ) + 1) hj
  rw [show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring] at hc
  rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring] at hT
  obtain ⟨⟨m, -, hm⟩, hx2⟩ := lemma_2 b hb he ((n : ℤ) - 1) (by omega) y hy
  set D2 : ℝ := (Dseq b ((n : ℤ) - 1) : ℝ) with hD2
  set D1 : ℝ := (Dseq b (n : ℤ) : ℝ) with hD1
  set D0 : ℝ := (Dseq b ((n : ℤ) + 1) : ℝ) with hD0
  have hD2p : 0 < D2 := by rw [hD2]; exact_mod_cast Dseq_pos b hb ((n : ℤ) - 1)
  have hD1p : 0 < D1 := by rw [hD1]; exact_mod_cast Dseq_pos b hb ((n : ℤ))
  have hD0p : 0 < D0 := by rw [hD0]; exact_mod_cast Dseq_pos b hb ((n : ℤ) + 1)
  have hTp : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · have := Dseq_pos b hb ((n : ℤ) + 1); rw [hT, h, mul_zero] at this; omega
    · exact h
  have hcp : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc; omega
    · exact h
  have hTr : (T : ℝ) = 2 * D2 * c := by rw [hc]; push_cast; ring
  have hD0e : D0 = D1 * T := by rw [hD0, hT]; push_cast; ring
  have hcr : (0 : ℝ) < c := by exact_mod_cast hcp
  -- the integer `a` of Lemma 1
  have haT : ((c * m : ℤ) : ℝ) / T = xi b ((n : ℤ) - 1) * y - 1 / 2 := by
    rw [hTr]
    push_cast
    rw [hm]
    field_simp
  have hL := lemma_1 (Dseq b (n : ℤ)) T (Dseq_pos b hb _) hTp (c * m) y
  rw [← hT] at hL
  have hxi := xi_succ_succ b n
  have hsum : ((c * m : ℤ) : ℝ) / T + y / D0 = xi b ((n : ℤ) + 1) * y - 1 / 2 := by
    rw [haT, hxi]
    ring
  rw [hsum, haT] at hL
  -- `hL : |y|_{D1} (x_{j-2} - |y|_{D1} / D0) ≤ |y|_{D0} x_j`
  have hy1 := normD_le (Dseq b (n : ℤ)) y
  have hyn := normD_nonneg (Dseq b (n : ℤ)) y
  have hx2' : 1 / (2 * D2) ≤ xseq b ((n : ℤ) - 1) y := hx2
  have hlam : lam b ((n : ℤ) + 1) = D1 * D2 / D0 := by
    unfold lam
    rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring, show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring]
  have hbound : normD (Dseq b (n : ℤ)) y / D0 ≤ xseq b ((n : ℤ) - 1) y * lam b ((n : ℤ) + 1) := by
    rw [hlam, div_le_iff₀ hD0p]
    have : xseq b ((n : ℤ) - 1) y * (D1 * D2 / D0) * D0 = xseq b ((n : ℤ) - 1) y * D2 * D1 := by
      field_simp
    rw [this]
    have h1 : 1 / 2 ≤ xseq b ((n : ℤ) - 1) y * D2 := by
      rw [div_le_iff₀ (by positivity)] at hx2'
      linarith
    nlinarith
  have hstep : normD (Dseq b (n : ℤ)) y * xseq b ((n : ℤ) - 1) y * (1 - lam b ((n : ℤ) + 1)) ≤
      normD (Dseq b ((n : ℤ) + 1)) y * xseq b ((n : ℤ) + 1) y := by
    unfold xseq at hbound ⊢
    nlinarith
  unfold Pseq
  rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring, show (n : ℤ) - 1 = (n : ℤ) - 1 by rfl]
  have hx1 := xseq_nonneg b (n : ℤ) y
  calc (1 - lam b ((n : ℤ) + 1)) *
        (normD (Dseq b (n : ℤ)) y * xseq b (n : ℤ) y * xseq b ((n : ℤ) - 1) y)
      = (normD (Dseq b (n : ℤ)) y * xseq b ((n : ℤ) - 1) y * (1 - lam b ((n : ℤ) + 1))) *
          xseq b (n : ℤ) y := by ring
    _ ≤ normD (Dseq b ((n : ℤ) + 1)) y * xseq b ((n : ℤ) + 1) y * xseq b (n : ℤ) y :=
        mul_le_mul_of_nonneg_right hstep hx1

theorem nd_half_int (m : ℤ) : nd ((m : ℝ) + 1 / 2) = 1 / 2 := by
  rw [add_comm, nd_add_int]
  unfold nd
  rw [round_eq]
  norm_num

theorem cb_eq (b : ℕ) (hb : 2 ≤ b) :
    cb b = 1 / 8 * (1 - 1 / (b : ℝ)) * (1 - 1 / (b : ℝ) - (1 / (b : ℝ)) ^ 3) := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  unfold cb
  field_simp

theorem eq_15 (b : ℕ) (hb : 2 ≤ b) (he : Even b) (y : ℝ) (hy : ∃ m : ℤ, y = m + 1 / 2) :
    Pseq b 0 y = 1 / 8 ∧ ∀ j : ℤ, 0 ≤ j → cb b ≤ Pseq b j y := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set r : ℝ := 1 / (b : ℝ) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 2 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) hb2
  have hP0 : Pseq b 0 y = 1 / 8 := by
    obtain ⟨m, rfl⟩ := hy
    unfold Pseq normD xseq xi
    rw [Dseq_of_nonpos b 0 le_rfl, show ((0 : ℤ) + 1).toNat = 1 by rfl,
      show ((0 : ℤ) - 1 + 1).toNat = 0 by rfl]
    simp only [xiN, Nat.cast_one, div_one, one_mul, zero_mul, zero_sub]
    have h1 : nd ((m : ℝ) + 1 / 2) = 1 / 2 := nd_half_int m
    have h2 : nd (1 / 2 : ℝ) = 1 / 2 := by simpa using nd_half_int 0
    rw [nd_neg, h2, h1]
    norm_num
  have hlam1 : lam b 1 = r := (eq_10 b hb).1
  have hlam2 : lam b 2 = r := (eq_10 b hb).2.1
  have hlamj : ∀ n : ℕ, 3 ≤ n → lam b n ≤ r ^ n := by
    intro n hn
    have := (eq_10 b hb).2.2 n (by exact_mod_cast hn)
    rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at this
  have hP1 : (1 - r) / 8 ≤ Pseq b 1 y := by
    have := lemma_3 b hb he 1 le_rfl y hy
    rw [hlam1, show (1 : ℤ) - 1 = 0 by norm_num, hP0] at this
    linarith
  have hP2 : (1 - r) * (1 - r) / 8 ≤ Pseq b 2 y := by
    have := lemma_3 b hb he 2 (by norm_num) y hy
    rw [hlam2, show (2 : ℤ) - 1 = 1 by norm_num] at this
    nlinarith
  -- the induction for `n ≥ 2`
  have hind : ∀ k : ℕ, 1 / 8 * (1 - r) * (1 - r - r ^ 3 + r ^ (k + 3)) ≤ Pseq b ((k : ℤ) + 2) y := by
    intro k
    induction k with
    | zero =>
      have : (1 - r - r ^ 3 + r ^ 3) = 1 - r := by ring
      simp only [Nat.cast_zero, zero_add, this]
      linarith
    | succ k ih =>
      have h3 := lemma_3 b hb he ((k : ℤ) + 3) (by omega) y hy
      rw [show (k : ℤ) + 3 - 1 = (k : ℤ) + 2 by ring] at h3
      have hl := hlamj (k + 3) (by omega)
      rw [show ((k + 3 : ℕ) : ℤ) = (k : ℤ) + 3 by push_cast; ring] at hl
      rw [show ((k + 1 : ℕ) : ℤ) + 2 = (k : ℤ) + 3 by push_cast; ring]
      have hPk := Pseq_nonneg b ((k : ℤ) + 2) y
      have hpow : r ^ (k + 3) ≤ r ^ 3 := pow_le_pow_of_le_one hr0.le (by linarith) (by omega)
      have hpos : 0 ≤ 1 - r ^ (k + 3) := by
        have : r ^ (k + 3) ≤ 1 := pow_le_one₀ hr0.le (by linarith)
        linarith
      have e1 : (1 - r ^ (k + 3)) * Pseq b ((k : ℤ) + 2) y ≤ Pseq b ((k : ℤ) + 3) y := by
        nlinarith
      have e2 : (1 - r ^ (k + 3)) * (1 / 8 * (1 - r) * (1 - r - r ^ 3 + r ^ (k + 3))) ≤
          (1 - r ^ (k + 3)) * Pseq b ((k : ℤ) + 2) y := mul_le_mul_of_nonneg_left ih hpos
      have e3 : 1 / 8 * (1 - r) * (1 - r - r ^ 3 + r ^ (k + 1 + 3)) ≤
          (1 - r ^ (k + 3)) * (1 / 8 * (1 - r) * (1 - r - r ^ 3 + r ^ (k + 3))) := by
        rw [show k + 1 + 3 = (k + 3) + 1 by ring, pow_succ r (k + 3)]
        have hq : 0 ≤ 1 - r := by linarith
        have hk : 0 ≤ r ^ (k + 3) := by positivity
        have hprod := mul_nonneg (mul_nonneg hq hk) (sub_nonneg.2 hpow)
        nlinarith [hprod]
      linarith
  refine ⟨hP0, fun j hj => ?_⟩
  rw [cb_eq b hb, ← hr]
  have hq : 0 ≤ 1 - r := by linarith
  have hr3 : 0 ≤ r ^ 3 := by positivity
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with h | h | h
  · rw [h, hP0]; nlinarith
  · rw [h]; nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) + 2 := ⟨(j - 2).toNat, by omega⟩
    have := hind k
    have hk : 0 ≤ r ^ (k + 3) := by positivity
    nlinarith

theorem fact_add_ge (n i : ℕ) (hn : 1 ≤ n) : n.factorial + i ≤ (n + i).factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show n + (i + 1) = (n + i) + 1 by ring, Nat.factorial_succ (n + i)]
    have h1 : 1 ≤ (n + i).factorial := Nat.factorial_pos _
    nlinarith

theorem tail_le (b : ℕ) (hb : 2 ≤ b) (g : ℕ → ℕ) (hg1 : 1 ≤ g 0) (hg : ∀ i, g 0 + i ≤ g i) :
    Summable (fun i => ((b : ℝ) ^ (g i).factorial)⁻¹) ∧
      ∑' i, ((b : ℝ) ^ (g i).factorial)⁻¹ ≤ 2 * ((b : ℝ) ^ (g 0).factorial)⁻¹ := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hbp : (0 : ℝ) < b := by linarith
  set c := ((b : ℝ) ^ (g 0).factorial)⁻¹ with hc
  have hle : ∀ i, ((b : ℝ) ^ (g i).factorial)⁻¹ ≤ c * (1 / 2) ^ i := by
    intro i
    have h1 : (g 0).factorial + i ≤ (g i).factorial :=
      (fact_add_ge (g 0) i hg1).trans (Nat.factorial_le (hg i))
    have h2 : (b : ℝ) ^ ((g 0).factorial + i) ≤ (b : ℝ) ^ (g i).factorial :=
      pow_le_pow_right₀ hb1 h1
    have h3 : (b : ℝ) ^ (g 0).factorial * 2 ^ i ≤ (b : ℝ) ^ ((g 0).factorial + i) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hb2 i) (by positivity)
    rw [hc, one_div, inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) (h3.trans h2)
  have hs : Summable (fun i : ℕ => c * (1 / 2 : ℝ) ^ i) := summable_geometric_two.mul_left c
  have hS : Summable (fun i => ((b : ℝ) ^ (g i).factorial)⁻¹) :=
    Summable.of_nonneg_of_le (fun i => by positivity) hle hs
  refine ⟨hS, ?_⟩
  calc ∑' i, ((b : ℝ) ^ (g i).factorial)⁻¹ ≤ ∑' i : ℕ, c * (1 / 2 : ℝ) ^ i :=
        hS.tsum_le_tsum hle hs
    _ = 2 * c := by rw [tsum_mul_left, tsum_geometric_two]; ring

theorem alpha1_summable (b : ℕ) (hb : 2 ≤ b) :
    Summable (fun k : ℕ => ((b : ℝ) ^ (2 * k + 1).factorial)⁻¹) :=
  (tail_le b hb (fun i => 2 * i + 1) (by simp) (fun i => by omega)).1

theorem alpha2_summable (b : ℕ) (hb : 2 ≤ b) :
    Summable (fun k : ℕ => ((b : ℝ) ^ (2 * k + 2).factorial)⁻¹) :=
  (tail_le b hb (fun i => 2 * i + 2) (by simp) (fun i => by omega)).1

theorem xiN_partial (b : ℕ) (K : ℕ) :
    xiN b (2 * K) = ∑ k ∈ Finset.range K, ((b : ℝ) ^ (2 * k + 1).factorial)⁻¹ ∧
    xiN b (2 * K + 1) = ∑ k ∈ Finset.range K, ((b : ℝ) ^ (2 * k + 2).factorial)⁻¹ := by
  induction K with
  | zero => simp [xiN]
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]
    constructor
    · rw [show 2 * (K + 1) = 2 * K + 2 by ring, xiN, Dseq_succ]
      push_cast
      rw [one_div]
    · rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by ring, xiN, Dseq_succ,
        show 2 * K + 1 + 1 = 2 * K + 2 by ring]
      push_cast
      rw [one_div]

theorem xi_nat (b n : ℕ) : xi b ((n : ℤ) - 1) = xiN b n := by
  unfold xi
  congr 1
  omega

theorem xi_nat' (b n : ℕ) : xi b (n : ℤ) = xiN b (n + 1) := by
  unfold xi
  congr 1

theorem normD_le_abs (D : ℕ) (hD : 0 < D) (y : ℝ) : normD D y ≤ |y| := by
  unfold normD
  have h := nd_le (y / D) 0
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hD'] at h
  calc (D : ℝ) * nd (y / D) ≤ D * (|y| / D) := mul_le_mul_of_nonneg_left h hD'.le
    _ = |y| := by field_simp

theorem theorem_1_ii (b : ℕ) (hb : 2 ≤ b) (he : Even b) :
    (∀ q : ℤ, cb b ≤ |(q : ℝ) - 1 / 2| * nd (alpha1 b * q - eta1 b) * nd (alpha2 b * q - eta2 b)) ∧
      1 / 8 - 1 / (4 * (b : ℝ)) < cb b := by
  refine ⟨fun q => ?_, ?_⟩
  · set y : ℝ := (q : ℝ) - 1 / 2 with hy
    have hyh : ∃ m : ℤ, y = m + 1 / 2 := ⟨q - 1, by rw [hy]; push_cast; ring⟩
    have hK : ∀ K : ℕ, 1 ≤ K → cb b ≤
        |y| * nd (xiN b (2 * K) * y - 1 / 2) * nd (xiN b (2 * K + 1) * y - 1 / 2) := by
      intro K _hK
      have h15 := (eq_15 b hb he y hyh).2 ((2 * K : ℕ) : ℤ) (by positivity)
      unfold Pseq xseq at h15
      rw [xi_nat', xi_nat] at h15
      have hn := normD_le_abs (Dseq b ((2 * K : ℕ) : ℤ)) (Dseq_pos b hb _) y
      have ha := nd_nonneg (xiN b (2 * K + 1) * y - 1 / 2)
      have hb' := nd_nonneg (xiN b (2 * K) * y - 1 / 2)
      calc cb b ≤ _ := h15
        _ ≤ |y| * nd (xiN b (2 * K + 1) * y - 1 / 2) * nd (xiN b (2 * K) * y - 1 / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn ha) hb'
        _ = _ := by ring
    have h1 := (alpha1_summable b hb).hasSum.tendsto_sum_nat
    have h2 := (alpha2_summable b hb).hasSum.tendsto_sum_nat
    have c1 : Continuous (fun s : ℝ => nd (s * y - 1 / 2)) :=
      nd_continuous.comp (by fun_prop)
    have hlim : Filter.Tendsto
        (fun K : ℕ => |y| * nd (xiN b (2 * K) * y - 1 / 2) * nd (xiN b (2 * K + 1) * y - 1 / 2))
        Filter.atTop (nhds (|y| * nd (alpha1 b * y - 1 / 2) * nd (alpha2 b * y - 1 / 2))) := by
      have e : (fun K : ℕ => |y| * nd (xiN b (2 * K) * y - 1 / 2) *
          nd (xiN b (2 * K + 1) * y - 1 / 2)) = fun K : ℕ =>
          |y| * (fun s : ℝ => nd (s * y - 1 / 2))
            (∑ k ∈ Finset.range K, ((b : ℝ) ^ (2 * k + 1).factorial)⁻¹) *
          (fun s : ℝ => nd (s * y - 1 / 2))
            (∑ k ∈ Finset.range K, ((b : ℝ) ^ (2 * k + 2).factorial)⁻¹) := by
        funext K
        rw [(xiN_partial b K).1, (xiN_partial b K).2]
      rw [e]
      exact (tendsto_const_nhds.mul ((c1.tendsto _).comp h1)).mul ((c1.tendsto _).comp h2)
    have hev : ∀ᶠ K : ℕ in Filter.atTop,
        cb b ≤ |y| * nd (xiN b (2 * K) * y - 1 / 2) * nd (xiN b (2 * K + 1) * y - 1 / 2) :=
      Filter.eventually_atTop.2 ⟨1, hK⟩
    have hfin := ge_of_tendsto hlim hev
    have e1 : alpha1 b * (q : ℝ) - eta1 b = alpha1 b * y - 1 / 2 := by
      rw [hy]; unfold eta1; ring
    have e2 : alpha2 b * (q : ℝ) - eta2 b = alpha2 b * y - 1 / 2 := by
      rw [hy]; unfold eta2; ring
    rw [e1, e2]
    exact hfin
  · have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hb0 : (0 : ℝ) < b := by linarith
    have hcb : cb b = 1 / 8 - 1 / (4 * (b : ℝ)) + ((b : ℝ) ^ 2 - b + 1) / (8 * (b : ℝ) ^ 4) := by
      unfold cb
      field_simp
      ring
    rw [hcb]
    have hpos : 0 < ((b : ℝ) ^ 2 - b + 1) / (8 * (b : ℝ) ^ 4) := by
      apply div_pos
      · nlinarith
      · positivity
    linarith

theorem theorem_1_particular_arch (b : ℕ) (hb : 2 ≤ b) (he : Even b) (q : ℤ) :
    (1 ≤ q → cb b ≤ |(q : ℝ)| * nd (alpha1 b * q - eta1 b) * nd (alpha2 b * q - eta2 b)) ∧
    (q ≤ -1 → 2 / 3 * cb b ≤
      |(q : ℝ)| * nd (alpha1 b * q - eta1 b) * nd (alpha2 b * q - eta2 b)) := by
  have h := (theorem_1_ii b hb he).1 q
  simp only [mul_assoc] at h ⊢
  have hP0 : 0 ≤ nd (alpha1 b * q - eta1 b) * nd (alpha2 b * q - eta2 b) :=
    mul_nonneg (nd_nonneg _) (nd_nonneg _)
  constructor
  · intro hq
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    rw [abs_of_pos (by linarith : (0 : ℝ) < q - 1 / 2)] at h
    rw [abs_of_pos (by linarith : (0 : ℝ) < q)]
    nlinarith
  · intro hq
    have hq' : (q : ℝ) ≤ -1 := by exact_mod_cast hq
    rw [abs_of_neg (by linarith : (q : ℝ) - 1 / 2 < 0)] at h
    rw [abs_of_neg (by linarith : (q : ℝ) < 0)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -(q : ℝ) - 1) hP0]

theorem partial_int (b K : ℕ) (hb : 2 ≤ b) (s : ℕ → ℕ) (hs : ∀ k, k < K → s k ≤ 2 * K) :
    ∃ z : ℤ, ((b : ℝ) ^ (2 * K).factorial) *
      ∑ k ∈ Finset.range K, ((b : ℝ) ^ (s k).factorial)⁻¹ = z := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨∑ k ∈ Finset.range K, ((b ^ ((2 * K).factorial - (s k).factorial) : ℕ) : ℤ), ?_⟩
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← pow_sub₀ _ hb0 (Nat.factorial_le (hs k hk))]

theorem gap_lt (b K N : ℕ) (hb : 2 ≤ b) (hK : N + 1 ≤ K) :
    2 * N * b ^ (2 * K).factorial < b ^ (2 * K + 1).factorial := by
  have hf : (2 * K).factorial + 2 * K ≤ (2 * K + 1).factorial := by
    rw [Nat.factorial_succ]
    have := Nat.factorial_pos (2 * K)
    nlinarith
  have h1 : b ^ (2 * K).factorial * b ^ (2 * K) ≤ b ^ (2 * K + 1).factorial := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) hf
  have h2 : 2 ^ (2 * K) ≤ b ^ (2 * K) := Nat.pow_le_pow_left hb _
  have h3 : 2 * K < 2 ^ (2 * K) := Nat.lt_two_pow_self
  have h4 : 0 < b ^ (2 * K).factorial := pow_pos (by omega) _
  nlinarith

theorem theorem_1_i (b : ℕ) (hb : 2 ≤ b) (he : Even b) (k₀ k₁ k₂ : ℤ)
    (h : (k₀ : ℝ) + k₁ * alpha1 b + k₂ * alpha2 b = 0) : k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0 := by
  -- the parity hypothesis is part of the paper's setting; the independence does not use it
  have _he : Even b := he
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hbp : (0 : ℝ) < b := by linarith
  set N : ℕ := k₁.natAbs + k₂.natAbs with hN
  have hNr : |(k₁ : ℝ)| + |(k₂ : ℝ)| = (N : ℝ) := by
    rw [hN]
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  -- Step 1: the relation holds for the partial sums at every level `K ≥ N + 1`.
  have hrel : ∀ K : ℕ, N + 1 ≤ K →
      (k₀ : ℝ) + k₁ * (∑ k ∈ Finset.range K, ((b : ℝ) ^ (2 * k + 1).factorial)⁻¹) +
        k₂ * (∑ k ∈ Finset.range K, ((b : ℝ) ^ (2 * k + 2).factorial)⁻¹) = 0 := by
    intro K hK
    set S1 := ∑ k ∈ Finset.range K, ((b : ℝ) ^ (2 * k + 1).factorial)⁻¹ with hS1
    set S2 := ∑ k ∈ Finset.range K, ((b : ℝ) ^ (2 * k + 2).factorial)⁻¹ with hS2
    obtain ⟨_, ht1⟩ := tail_le b hb (fun i => 2 * (i + K) + 1) (by simp) (fun i => by omega)
    obtain ⟨_, ht2⟩ := tail_le b hb (fun i => 2 * (i + K) + 2) (by simp) (fun i => by omega)
    simp only [zero_add] at ht1 ht2
    set T1 := ∑' i : ℕ, ((b : ℝ) ^ (2 * (i + K) + 1).factorial)⁻¹ with hT1
    set T2 := ∑' i : ℕ, ((b : ℝ) ^ (2 * (i + K) + 2).factorial)⁻¹ with hT2
    have hA1 : alpha1 b = S1 + T1 := ((alpha1_summable b hb).sum_add_tsum_nat_add K).symm
    have hA2 : alpha2 b = S2 + T2 := ((alpha2_summable b hb).sum_add_tsum_nat_add K).symm
    have hT1n : 0 ≤ T1 := tsum_nonneg fun i => by positivity
    have hT2n : 0 ≤ T2 := tsum_nonneg fun i => by positivity
    set c1 := ((b : ℝ) ^ (2 * K + 1).factorial)⁻¹ with hc1
    have hc2 : ((b : ℝ) ^ (2 * K + 2).factorial)⁻¹ ≤ c1 :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hb1 (Nat.factorial_le (by omega)))
    have hT2' : T2 ≤ 2 * c1 := ht2.trans (by linarith)
    set D : ℝ := (b : ℝ) ^ (2 * K).factorial with hD
    have hDp : 0 < D := by positivity
    obtain ⟨z1, hz1⟩ := partial_int b K hb (fun k => 2 * k + 1) (fun k hk => by omega)
    obtain ⟨z2, hz2⟩ := partial_int b K hb (fun k => 2 * k + 2) (fun k hk => by omega)
    set z : ℤ := k₀ * ((b ^ (2 * K).factorial : ℕ) : ℤ) + k₁ * z1 + k₂ * z2 with hz
    have hzr : (z : ℝ) = D * ((k₀ : ℝ) + k₁ * S1 + k₂ * S2) := by
      rw [hz]
      push_cast
      rw [← hz1, ← hz2, hD]
      ring
    have hzt : (z : ℝ) = -(D * (k₁ * T1 + k₂ * T2)) := by
      rw [hzr]
      rw [hA1, hA2] at h
      linear_combination D * h
    have habs : |(k₁ : ℝ) * T1 + k₂ * T2| ≤ (N : ℝ) * (2 * c1) := by
      rw [← hNr]
      calc |(k₁ : ℝ) * T1 + k₂ * T2| ≤ |(k₁ : ℝ)| * T1 + |(k₂ : ℝ)| * T2 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hT1n, abs_of_nonneg hT2n]
        _ ≤ |(k₁ : ℝ)| * (2 * c1) + |(k₂ : ℝ)| * (2 * c1) := by
            gcongr
        _ = _ := by ring
    have hgap : (2 * N : ℝ) * D < (b : ℝ) ^ (2 * K + 1).factorial := by
      have := gap_lt b K N hb hK
      rw [hD]
      exact_mod_cast this
    have hDc : (N : ℝ) * (2 * c1) * D < 1 := by
      rw [hc1]
      have hpp : (0 : ℝ) < (b : ℝ) ^ (2 * K + 1).factorial := by positivity
      rw [show (N : ℝ) * (2 * ((b : ℝ) ^ (2 * K + 1).factorial)⁻¹) * D =
        (2 * N : ℝ) * D / (b : ℝ) ^ (2 * K + 1).factorial by field_simp]
      rw [div_lt_one hpp]
      exact hgap
    have hz0 : |(z : ℝ)| < 1 := by
      rw [hzt, abs_neg, abs_mul, abs_of_pos hDp]
      calc D * |(k₁ : ℝ) * T1 + k₂ * T2| ≤ D * ((N : ℝ) * (2 * c1)) :=
            mul_le_mul_of_nonneg_left habs hDp.le
        _ = (N : ℝ) * (2 * c1) * D := by ring
        _ < 1 := hDc
    have hz00 : z = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast hz0
    rw [hz00, Int.cast_zero] at hzr
    rcases mul_eq_zero.1 hzr.symm with h0 | h0
    · exact absurd h0 hDp.ne'
    · exact h0
  -- Step 2: compare the levels `K` and `K + 1`.
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = N + 1 := ⟨_, rfl⟩
  have r0 := hrel K (by omega)
  have r1 := hrel (K + 1) (by omega)
  rw [Finset.sum_range_succ _ K, Finset.sum_range_succ _ K] at r1
  have hd : (k₁ : ℝ) * ((b : ℝ) ^ (2 * K + 1).factorial)⁻¹ +
      k₂ * ((b : ℝ) ^ (2 * K + 2).factorial)⁻¹ = 0 := by linear_combination r1 - r0
  have hle : (2 * K + 1).factorial ≤ (2 * K + 2).factorial := Nat.factorial_le (by omega)
  have hb0 : (b : ℝ) ≠ 0 := hbp.ne'
  have hint : (k₁ : ℝ) * (b : ℝ) ^ ((2 * K + 2).factorial - (2 * K + 1).factorial) + k₂ = 0 := by
    have hpow := pow_sub₀ (b : ℝ) hb0 hle
    have hq : (0 : ℝ) < (b : ℝ) ^ (2 * K + 2).factorial := by positivity
    have := congrArg (fun t => t * (b : ℝ) ^ (2 * K + 2).factorial) hd
    simp only [zero_mul] at this
    rw [hpow]
    field_simp at this ⊢
    linear_combination this
  have hintZ : k₁ * ((b ^ ((2 * K + 2).factorial - (2 * K + 1).factorial) : ℕ) : ℤ) + k₂ = 0 := by
    exact_mod_cast hint
  have hk1 : k₁ = 0 := by
    by_contra hne
    set g := (2 * K + 2).factorial - (2 * K + 1).factorial with hg
    have hgK : 2 * K + 1 ≤ g := by
      have e1 : (2 * K + 2).factorial = (2 * K + 2) * (2 * K + 1).factorial := Nat.factorial_succ _
      have e2 : (2 * K + 2) * (2 * K + 1).factorial =
          (2 * K + 1).factorial + (2 * K + 1) * (2 * K + 1).factorial := by ring
      have e3 : 2 * K + 1 ≤ (2 * K + 1) * (2 * K + 1).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      rw [hg, e1, e2]
      omega
    have hk2 : k₂.natAbs = k₁.natAbs * b ^ g := by
      have : k₂ = -(k₁ * ((b ^ g : ℕ) : ℤ)) := by linear_combination hintZ
      rw [this, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    have hk1p : 1 ≤ k₁.natAbs := Int.natAbs_pos.2 hne
    have hbg : 2 ^ g ≤ b ^ g := Nat.pow_le_pow_left hb _
    have hgl : g < 2 ^ g := Nat.lt_two_pow_self
    have : b ^ g ≤ k₂.natAbs := by rw [hk2]; nlinarith
    omega
  have hk2 : k₂ = 0 := by rw [hk1] at hintZ; linarith
  refine ⟨?_, hk1, hk2⟩
  rw [hk1, hk2] at r0
  simp only [Int.cast_zero, zero_mul, add_zero] at r0
  exact_mod_cast r0

/-! Tests: non-vacuity, negative tests and small instances matching `examples/nums.out`. -/

/-- The hypotheses `2 ≤ b` and `Even b` hold for `b = 2`, and `y = 1/2` is a half-integer. -/
theorem test_hyp_nonvacuous : 2 ≤ 2 ∧ Even 2 ∧ ∃ m : ℤ, (1 / 2 : ℝ) = m + 1 / 2 :=
  ⟨le_rfl, even_two, ⟨0, by norm_num⟩⟩

/-- `c_2 = 3/128`, as computed in `examples/nums.out`. -/
theorem test_cb_two : cb 2 = 3 / 128 := by
  unfold cb; norm_num

/-- Negative test: the constant is not `1/8`. -/
theorem test_cb_two_ne : cb 2 ≠ 1 / 8 := by
  rw [test_cb_two]; norm_num

/-- `c'_2 = 1/128`. -/
theorem test_cb'_two : cb' 2 = 1 / 128 := by
  unfold cb'; norm_num

/-- Small cases of (8): `D_1 = 2`, `D_2 = 4`, `D_3 = 64` for `b = 2`, and `λ_3 = 1/8`. -/
theorem test_D_small : Dseq 2 1 = 2 ∧ Dseq 2 2 = 4 ∧ Dseq 2 3 = 64 ∧ lam 2 3 = 1 / 8 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  unfold lam
  rw [show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) - 2 = 1 by norm_num,
    show Dseq 2 3 = 64 by decide, show Dseq 2 2 = 4 by decide, show Dseq 2 1 = 2 by decide]
  norm_num

/-- An instance of Theorem 1(ii) for `b = 2` and `q = 0`. -/
theorem test_thm1_q0 :
    3 / 128 ≤ |((0 : ℤ) : ℝ) - 1 / 2| * nd (alpha1 2 * ((0 : ℤ) : ℝ) - eta1 2) *
      nd (alpha2 2 * ((0 : ℤ) : ℝ) - eta2 2) := by
  rw [← test_cb_two]
  exact (theorem_1_ii 2 le_rfl even_two).1 0

/-- Consequence of Theorem 1(i): `α_1` is irrational for `b = 2`. -/
theorem test_alpha1_irrational (p q : ℤ) (hq : q ≠ 0) : (q : ℝ) * alpha1 2 ≠ p := by
  intro h
  have := theorem_1_i 2 le_rfl even_two (-p) q 0 (by push_cast; linarith)
  exact hq this.2.1

/-- Lemma 2 at `j = 1`, `b = 2`, `y = 1/2`: `x_1 ≥ 1/4`. -/
theorem test_lemma2 : 1 / (2 * (Dseq 2 1 : ℝ)) ≤ xseq 2 1 (1 / 2) :=
  (lemma_2 2 le_rfl even_two 1 (by norm_num) (1 / 2) ⟨0, by norm_num⟩).2

end Moshchevitin2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Moshchevitin2026 in
theorem solution (b : ℕ) (hb : 2 ≤ b) (he : Even b) (q : ℤ) :
    (1 ≤ q → cb b ≤ |(q : ℝ)| * nd (alpha1 b * q - eta1 b) * nd (alpha2 b * q - eta2 b)) ∧
    (q ≤ -1 → 2 / 3 * cb b ≤ |(q : ℝ)| * nd (alpha1 b * q - eta1 b) * nd (alpha2 b * q - eta2 b)) := by
  apply Moshchevitin2026.theorem_1_particular_arch <;> assumption
