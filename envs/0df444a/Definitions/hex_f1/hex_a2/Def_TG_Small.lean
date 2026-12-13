-- Prove2me | Definitions.hex_f1.hex_a2.Def_TG_Small
-- name    : TG_Small
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T12:15:42.238509+00:00
-- url     : https://prove2.me/theorems/f1a2e2ad-5a9e-5e8e-ae91-66db017c469b
-- title:
--   Type I port chunk TG_Small (kernel numerics)
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG_Small
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib

/-!
# Kernel-checked bounds for small arguments (ported from `Prelim/SmallPsi.lean` + `Prelim/SmallMertens.lean`)

These provide unconditional (no PlattGRH, no deep estimates) numerical bounds for small
arguments, checked by the Lean kernel via `decide +kernel`.  Used by `TG23b` to prove
`log_lo`/`log_hi` for `1 ≤ j ≤ 16`.
-/

open Finset

namespace TernaryGoldbach.Prelim.Small

/-- `T(f) = ∑_{i<12} f^i/i!`. -/
def T12 (f : ℚ) : ℚ := ∑ i ∈ range 12, f ^ i / (i.factorial : ℚ)

/-- `e_lo^a` with `e_lo = 2.7182818283`, from natural-number powers. -/
def ELpow (a : ℕ) : ℚ := ((27182818283 ^ a : ℕ) : ℚ) / ((10 ^ (10 * a) : ℕ) : ℚ)

/-- The check `L < e_lo^a · T(f)` where `(cN/cD) n = a + f`. -/
def chkStep (cN cD n L : ℕ) : Bool :=
  decide (((L : ℕ) : ℚ) < ELpow (cN * n / cD) * T12 (((cN * n % cD : ℕ) : ℚ) / cD))

/-- Checks `chkStep` at `n+1, …, n+k`, carrying `L = lcm(1, …, n)`. -/
def loop (cN cD : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, L =>
    chkStep cN cD (n + 1) (Nat.lcm L (n + 1)) && loop cN cD k (n + 1) (Nat.lcm L (n + 1))

theorem lcmUpto_succ (n : ℕ) : Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := by
  have h : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext m; simp only [mem_Icc, mem_insert]; omega
  rw [Nat.lcmUpto, h, Finset.lcm_insert, Nat.lcmUpto]
  simp only [id, lcm_eq_nat_lcm, Nat.lcm_comm]

theorem lcmUpto_zero : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]

theorem loop_spec (cN cD : ℕ) : ∀ k n, loop cN cD k n (Nat.lcmUpto n) = true →
    ∀ m, n < m → m ≤ n + k → chkStep cN cD m (Nat.lcmUpto m) = true := by
  intro k
  induction k with
  | zero => intro n _ m h1 h2; omega
  | succ k ih =>
    intro n h m h1 h2
    rw [loop, Bool.and_eq_true, ← lcmUpto_succ] at h
    rcases (show m = n + 1 ∨ n + 1 < m by omega) with rfl | hm
    · exact h.1
    · exact ih (n + 1) h.2 m hm (by omega)

theorem T12_le_exp {f : ℚ} (hf : 0 ≤ f) : ((T12 f : ℚ) : ℝ) ≤ Real.exp f := by
  have h := Real.sum_le_exp_of_nonneg (x := (f : ℝ)) (by exact_mod_cast hf) 12
  unfold T12; push_cast; exact h

theorem ELpow_le (a : ℕ) : ((ELpow a : ℚ) : ℝ) ≤ Real.exp a := by
  have he := Real.exp_one_gt_d9
  have e : ((ELpow a : ℚ) : ℝ) = (2.7182818283 : ℝ) ^ a := by
    unfold ELpow; push_cast
    rw [pow_mul, ← div_pow]; norm_num
  rw [e, ← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) he.le a

/-- A successful check gives `log L < (cN/cD) n`. -/
theorem log_lt_of_chk {cN cD n L : ℕ} (hD : 0 < cD) (hL : 0 < L)
    (h : chkStep cN cD n L = true) : Real.log L < (cN : ℝ) / cD * n := by
  unfold chkStep at h
  have h' := of_decide_eq_true h
  set a := cN * n / cD
  set r := cN * n % cD
  have hr0 : (0 : ℚ) ≤ ((r : ℕ) : ℚ) / cD := by positivity
  have hq : ((L : ℕ) : ℝ) < ((ELpow a : ℚ) : ℝ) * ((T12 (((r : ℕ) : ℚ) / cD) : ℚ) : ℝ) := by
    exact_mod_cast h'
  have hE : ((ELpow a : ℚ) : ℝ) * ((T12 (((r : ℕ) : ℚ) / cD) : ℚ) : ℝ) ≤
      Real.exp a * Real.exp (((((r : ℕ) : ℚ) / cD : ℚ) : ℝ)) :=
    mul_le_mul (ELpow_le a) (T12_le_exp hr0) (by
      have := T12_le_exp hr0; have := Real.exp_pos (((((r : ℕ) : ℚ) / cD : ℚ) : ℝ))
      unfold T12; positivity) (Real.exp_pos _).le
  have hsum : (a : ℝ) + ((((r : ℕ) : ℚ) / cD : ℚ) : ℝ) = (cN : ℝ) / cD * n := by
    have hdm := Nat.div_add_mod (cN * n) cD
    have hD' : (cD : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have : (cD : ℝ) * a + r = cN * n := by exact_mod_cast hdm
    push_cast
    field_simp
    linarith
  rw [Real.log_lt_iff_lt_exp (by exact_mod_cast hL), ← hsum, Real.exp_add]
  exact hq.trans_le hE

/-- `e_hi^a` with `e_hi = 2.7182818286 > e`. -/
def EHpow (a : ℕ) : ℚ := ((27182818286 ^ a : ℕ) : ℚ) / ((10 ^ (10 * a) : ℕ) : ℚ)

/-- An upper bound for `e^f`, `0 ≤ f ≤ 1`: `∑_{i<12} f^i/i! + f^12 · 13/(12! · 12)`. -/
def T12up (f : ℚ) : ℚ := T12 f + f ^ 12 * (13 / ((Nat.factorial 12 : ℚ) * 12))

/-- The check `e_hi^a · T12up(f) ≤ L` where `cN/cD = a + f`. -/
def chkLow (cN cD L : ℕ) : Bool :=
  decide (EHpow (cN / cD) * T12up (((cN % cD : ℕ) : ℚ) / cD) ≤ ((L : ℕ) : ℚ))

theorem EHpow_ge (a : ℕ) : Real.exp a ≤ ((EHpow a : ℚ) : ℝ) := by
  have he := Real.exp_one_lt_d9
  have e : ((EHpow a : ℚ) : ℝ) = (2.7182818286 : ℝ) ^ a := by
    unfold EHpow; push_cast
    rw [pow_mul, ← div_pow]; norm_num
  rw [e, ← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le he.le a

theorem exp_le_T12up {f : ℚ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : Real.exp f ≤ ((T12up f : ℚ) : ℝ) := by
  have hf0 : (0 : ℝ) ≤ f := by exact_mod_cast h0
  have hf1 : |(f : ℝ)| ≤ 1 := by rw [abs_of_nonneg hf0]; exact_mod_cast h1
  have h := Real.exp_bound hf1 (n := 12) (by norm_num)
  rw [abs_of_nonneg hf0] at h
  have h' := (abs_le.1 h).2
  unfold T12up T12; push_cast
  norm_num [Nat.factorial] at h' ⊢
  linarith

/-- A successful check gives `cN/cD ≤ log L`. -/
theorem le_log_of_chk {cN cD L : ℕ} (hD : 0 < cD) (hL : 0 < L)
    (h : chkLow cN cD L = true) : (cN : ℝ) / cD ≤ Real.log L := by
  unfold chkLow at h
  have h' := of_decide_eq_true h
  set a := cN / cD
  set r := cN % cD
  have hr0 : (0 : ℚ) ≤ ((r : ℕ) : ℚ) / cD := by positivity
  have hr1 : ((r : ℕ) : ℚ) / cD ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hD)]; exact_mod_cast (Nat.mod_lt _ hD).le
  have hq : ((EHpow a : ℚ) : ℝ) * ((T12up (((r : ℕ) : ℚ) / cD) : ℚ) : ℝ) ≤ ((L : ℕ) : ℝ) := by
    exact_mod_cast h'
  have hE : Real.exp a * Real.exp (((((r : ℕ) : ℚ) / cD : ℚ) : ℝ)) ≤
      ((EHpow a : ℚ) : ℝ) * ((T12up (((r : ℕ) : ℚ) / cD) : ℚ) : ℝ) :=
    mul_le_mul (EHpow_ge a) (exp_le_T12up hr0 hr1) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans (EHpow_ge a))
  have hsum : (a : ℝ) + ((((r : ℕ) : ℚ) / cD : ℚ) : ℝ) = (cN : ℝ) / cD := by
    have hdm := Nat.div_add_mod cN cD
    have hD' : (cD : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have : (cD : ℝ) * a + r = cN := by exact_mod_cast hdm
    push_cast
    field_simp
    linarith
  rw [Real.le_log_iff_exp_le (by exact_mod_cast hL), ← hsum, Real.exp_add]
  exact hE.trans hq

/-- `∑_{m ≤ n} Λ(m) f(m) = ∑_{p ≤ n} ∑_{k ≤ log_p n} log p · f(p^k)` (as in Mathlib's
`Chebyshev.psi_eq_sum_mul_log_prime`, with a weight). -/
theorem sum_vonMangoldt_mul_eq (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) * f m =
      ∑ p ∈ Nat.primesLE n, ∑ k ∈ Icc 1 (p.log n), Real.log p * f (p ^ k) := calc
  _ = ∑ m ∈ ((Icc 1 n).filter Nat.Prime).biUnion fun p ↦ image (p ^ ·) (Icc 1 (p.log n)),
        (ArithmeticFunction.vonMangoldt m : ℝ) * f m := by
    refine (sum_subset (fun q hq ↦ ?_) fun x hx ↦ ?_).symm
    · simp only [mem_biUnion, mem_filter, mem_Icc, mem_image] at hq ⊢
      obtain ⟨p, _, k, ⟨_, hk⟩, rfl⟩ := hq
      exact ⟨by grind, Nat.pow_le_of_le_log (by linarith) hk⟩
    · intro hnot
      refine mul_eq_zero_of_left ?_ _
      simp only [mem_biUnion, mem_filter, mem_Icc, mem_image, not_exists, not_and, and_imp] at hnot
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_nat_iff]
      rintro ⟨p, k, hp, hk, rfl⟩
      simp only [mem_Icc] at hx
      have hpn : p ≤ n := (Nat.le_of_dvd (by lia) (dvd_pow_self p hk.ne')).trans hx.2
      exact hnot p hp.one_le hpn hp k (by lia) (Nat.le_log_of_pow_le hp.one_lt hx.2) rfl
  _ = ∑ p ∈ Icc 1 n with p.Prime, ∑ q ∈ image (fun k ↦ p ^ k) (Icc 1 (p.log n)),
        (ArithmeticFunction.vonMangoldt q : ℝ) * f q := by
      rw [sum_biUnion <| by rw [pairwiseDisjoint_iff]; grind [Nat.Prime.pow_inj']]
  _ = ∑ p ∈ Nat.primesLE n, ∑ k ∈ Icc 1 (p.log n),
        (ArithmeticFunction.vonMangoldt (p ^ k) : ℝ) * f (p ^ k) := by
      refine sum_congr (Nat.primesLE_eq_filter_Icc_one n).symm fun p hp ↦ ?_
      exact sum_image fun a _ b _ hab ↦
        Nat.pow_right_injective (Nat.two_le_of_mem_primesLE hp) hab
  _ = _ := by
      refine sum_congr rfl fun p hp ↦ sum_congr rfl fun k hk ↦ ?_
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by simp at hk; lia),
        ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]

end TernaryGoldbach.Prelim.Small


