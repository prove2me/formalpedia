-- Prove2me | solution 1 for BlindNRMLS.lemma_EC_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:27.921624+00:00
-- url     : https://prove2.me/submissions/c0f68f6e-ee87-4c83-b495-5746c6310c9b

import Mathlib
import Definitions.hex_44.hex_b0.Def_BlindNRMLS_nu

open BlindNRMLS

-- Index the unrounded grid starting at zero, corresponding to epoch one.
private noncomputable def ecE (ν n : ℕ) : ℝ :=
  (2 - (2 : ℝ) ^ (-(n : ℝ))) / (2 - (2 : ℝ) ^ (-(ν : ℝ)))

private lemma ecDen (ν : ℕ) : 0 < 2 - (2 : ℝ) ^ (-(ν : ℝ)) := by
  have h : (2 : ℝ) ^ (-(ν : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  linarith

private lemma ecMono (ν : ℕ) : Monotone (ecE ν) := by
  intro m n h
  apply div_le_div_of_nonneg_right _ (ecDen ν).le
  apply sub_le_sub_left
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast h))

private lemma ecNext (ν n : ℕ) : ecE ν (n + 1) = ecE ν 0 + ecE ν n / 2 := by
  unfold ecE
  rw [Nat.cast_zero, neg_zero, Real.rpow_zero, Nat.cast_add, Nat.cast_one, neg_add,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
  ring

private noncomputable def ecX (T K : ℝ) (ν n : ℕ) : ℝ :=
  K ^ (1 - ecE ν n) * T ^ ecE ν n

private lemma ecFloor (T K ν n : ℕ) :
    tSched T K ν (n + 1) = ⌊ecX T K ν n⌋₊ := by
  simp [tSched, ecX, ecE]

private lemma ecPos {T K : ℝ} (ht : 0 < T) (hk : 0 < K) (ν n : ℕ) :
    0 < ecX T K ν n := by
  unfold ecX
  positivity

private lemma ecLog {T K : ℝ} (ht : 0 < T) (hk : 0 < K) (ν n : ℕ) :
    Real.log (ecX T K ν n) = Real.log K + ecE ν n * (Real.log T - Real.log K) := by
  unfold ecX
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hk, Real.log_rpow ht]
  ring

private lemma ecRec {T K : ℝ} (ht : 0 < T) (hk : 0 < K) (ν n : ℕ) :
    ecX T K ν (n + 1) * Real.sqrt K = ecX T K ν 0 * Real.sqrt (ecX T K ν n) := by
  have hp := ecPos ht hk ν
  apply Real.log_injOn_pos (mul_pos (hp _) (Real.sqrt_pos.2 hk))
    (mul_pos (hp _) (Real.sqrt_pos.2 (hp _)))
  rw [Real.log_mul (hp _).ne' (Real.sqrt_pos.2 hk).ne',
    Real.log_mul (hp _).ne' (Real.sqrt_pos.2 (hp _)).ne',
    Real.log_sqrt hk.le, Real.log_sqrt (hp _).le,
    ecLog ht hk, ecLog ht hk, ecLog ht hk, ecNext]
  ring

-- Pay for each increment by the change in the logarithm of the rounded grid.
private lemma ecCharge {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC : b / Real.sqrt a ≤ C) :
    (b - a) / Real.sqrt a ≤ C * (Real.log b - Real.log a) := by
  have hb := ha.trans_le hab
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  calc
    (b - a) / Real.sqrt a = b / Real.sqrt a * (1 - a / b) := by
      have hs := Real.sqrt_pos.2 ha
      field_simp
    _ ≤ C * (Real.log b - Real.log a) :=
      mul_le_mul hC (by linarith) (sub_nonneg.mpr ((div_le_one hb).2 hab))
        ((div_pos hb (Real.sqrt_pos.2 ha)).le.trans hC)

private lemma ecSum (a : ℕ → ℝ) (C : ℝ) (h0 : 0 ≤ C * Real.log (a 1))
    (hs : ∀ n : ℕ, (a (n + 2) - a (n + 1)) / Real.sqrt (a (n + 1)) ≤
      C * (Real.log (a (n + 2)) - Real.log (a (n + 1)))) (m : ℕ) :
    ∑ r ∈ Finset.Icc 2 (m + 1), (a r - a (r - 1)) / Real.sqrt (a (r - 1)) ≤
      C * Real.log (a (m + 1)) := by
  induction m with
  | zero => simpa using h0
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1 + 1), Nat.add_sub_cancel]
    exact (add_le_add ih (hs n)).trans (by rw [mul_sub]; exact le_of_eq (by ring))

theorem solution (T K ν l : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) (hl : l ≤ ν + 1) :
    ∑ r ∈ Finset.Icc 2 l,
        ((tSched T K ν r : ℝ) - (tSched T K ν (r - 1) : ℝ)) / Real.sqrt (tSched T K ν (r - 1) : ℝ) ≤
      8 * Real.log T / Real.sqrt K * (tSched T K ν 1 : ℝ) := by
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have ht1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hk : (0 : ℝ) < K := zero_lt_one.trans_le hk1
  have ht : (0 : ℝ) < T := zero_lt_one.trans_le ht1
  have hlogT := Real.log_nonneg ht1
  have hrhs : 0 ≤ 8 * Real.log T / Real.sqrt K * (tSched T K ν 1 : ℝ) := by positivity
  cases l with
  | zero => simpa using hrhs
  | succ m =>
    let a : ℕ → ℝ := fun i => (tSched T K ν i : ℝ)
    let x := ecX T K ν
    have hx : ∀ n, 0 < x n := ecPos ht hk ν
    have hfloor (n : ℕ) : a (n + 1) = (⌊x n⌋₊ : ℝ) := by
      simp only [a, x, ecFloor]
    rcases le_total (Real.log T) (Real.log K) with h | h
    · have anti : Antitone x := by
        intro i j hij
        apply (Real.log_le_log_iff (hx j) (hx i)).1
        rw [ecLog ht hk, ecLog ht hk]
        exact add_le_add le_rfl (mul_le_mul_of_nonpos_right (ecMono ν hij) (sub_nonpos.2 h))
      refine le_trans (Finset.sum_nonpos ?_) hrhs
      intro r hr
      have hr2 := (Finset.mem_Icc.1 hr).1
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n + 1 + 1 := ⟨r - 2, by omega⟩
      rw [Nat.add_sub_cancel, ecFloor, ecFloor]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (Nat.cast_le.2 (Nat.floor_mono (anti (Nat.le_succ n)))))
        (Real.sqrt_nonneg _)
    · have mono : Monotone x := by
        intro i j hij
        apply (Real.log_le_log_iff (hx i) (hx j)).1
        rw [ecLog ht hk, ecLog ht hk]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ecMono ν hij) (sub_nonneg.2 h))
      have ha (n : ℕ) : 1 ≤ a (n + 1) := by
        have hxK : (K : ℝ) ≤ x n := by
          apply (Real.log_le_log_iff hk (hx n)).1
          rw [ecLog ht hk]
          exact le_add_of_nonneg_right
            (mul_nonneg (div_nonneg (ecDen n).le (ecDen ν).le) (sub_nonneg.2 h))
        rw [hfloor]
        exact_mod_cast (Nat.floor_pos.2 (hk1.trans hxK) : 1 ≤ ⌊x n⌋₊)
      have hlow (n : ℕ) : a (n + 1) ≤ x n := by
        rw [hfloor]
        exact Nat.floor_le (hx n).le
      have hupp (n : ℕ) : x n ≤ 2 * a (n + 1) := by
        have hu := Nat.lt_floor_add_one (x n)
        rw [← hfloor] at hu
        linarith [ha n]
      let C := 8 * a 1 / Real.sqrt K
      have ha1 : 1 ≤ a 1 := ha 0
      have hc : 0 ≤ C := by unfold C; positivity
      have hs (n : ℕ) : (a (n + 2) - a (n + 1)) / Real.sqrt (a (n + 1)) ≤
          C * (Real.log (a (n + 2)) - Real.log (a (n + 1))) := by
        have hap := zero_lt_one.trans_le (ha n)
        apply ecCharge hap
        · rw [hfloor (n + 1), hfloor n]
          exact Nat.cast_le.2 (Nat.floor_mono (mono (Nat.le_succ n)))
        have hsqrt : Real.sqrt (x n) ≤ 2 * Real.sqrt (a (n + 1)) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt hap.le]
          linarith [hupp n]
        apply (div_le_div_iff₀ (Real.sqrt_pos.2 hap) (Real.sqrt_pos.2 hk)).2
        calc
          a (n + 2) * Real.sqrt K ≤ x (n + 1) * Real.sqrt K :=
            mul_le_mul_of_nonneg_right (hlow (n + 1)) (Real.sqrt_nonneg _)
          _ = x 0 * Real.sqrt (x n) := ecRec ht hk ν n
          _ ≤ (4 * a 1) * (2 * Real.sqrt (a (n + 1))) := by
            have h0 : x 0 ≤ 2 * a 1 := hupp 0
            exact mul_le_mul (by linarith) hsqrt (Real.sqrt_nonneg _) (by positivity)
          _ = 8 * a 1 * Real.sqrt (a (n + 1)) := by ring
      have hend : x ν = T := by
        have he : ecE ν ν = 1 := div_self (ecDen ν).ne'
        simp [x, ecX, he]
      have hfinal : a (m + 1) ≤ T := (hlow m).trans ((mono (by omega : m ≤ ν)).trans_eq hend)
      calc
        _ ≤ C * Real.log (a (m + 1)) := ecSum a C (mul_nonneg hc (Real.log_nonneg ha1)) hs m
        _ ≤ C * Real.log T := mul_le_mul_of_nonneg_left
          (Real.log_le_log (zero_lt_one.trans_le (ha m)) hfinal) hc
        _ = _ := by unfold C a; ring
