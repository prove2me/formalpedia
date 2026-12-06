-- Prove2me | Definitions.hex_ad.hex_ce.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowBound
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowBound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:34:21.093587+00:00
-- url     : https://prove2.me/theorems/adcea892-4124-5f52-af8e-5e9b640217e4
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowBound
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowBound` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 36 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowBound of the rnote repository at 10f18208.

import Definitions.hex_99.hex_fd.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRow

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.2.2: uniform remainder bound for the normalized terminal row

Continuing dot's design (rnote branch research-dot/rnote-collaboration-20261001 @7ad1dda43d).
The normalized terminal row `tp q a k x` satisfies a uniform-in-`k` estimate
`‖tp q a k x - tp q a k 0‖ ≤ C * ‖x‖` for `‖x‖ ≤ 1`.  The proof diagonalizes the
unperturbed period-six step with the two modes `rVal`, `sVal` (both of modulus one), so the
perturbation only contributes a summable factor `∏ (1 + κ ‖x‖ ‖q‖ ^ i)`.

Consequence (generic case of dot's large-`j` regime): for `a ≠ 0, -1`,
eventually in `j`, `tp q a k (q ^ j) ≠ 0` for every `k`.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowBound

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow

lemma rVal_add_sVal : rVal + sVal = 1 := by
  have hs := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
  simp only [rVal, sVal]
  linear_combination -hs

/-- First coordinate of the transfer vector. -/
noncomputable def uu (q a : ℂ) (k : ℕ) (x : ℂ) : ℂ := tp q a (k + 1) x
/-- Second coordinate of the transfer vector. -/
noncomputable def vv (q a : ℂ) (k : ℕ) (x : ℂ) : ℂ := tp q a k (x * q)
/-- Mode coordinate attached to `rVal`. -/
noncomputable def alpha (q a : ℂ) (k : ℕ) (x : ℂ) : ℂ := uu q a k x - sVal * vv q a k x
/-- Mode coordinate attached to `sVal`. -/
noncomputable def beta (q a : ℂ) (k : ℕ) (x : ℂ) : ℂ := uu q a k x - rVal * vv q a k x

lemma uu_succ (q a : ℂ) (k : ℕ) (x : ℂ) :
    uu q a (k + 1) x = (1 + x * q) * uu q a k (x * q) - vv q a k (x * q) := by
  simp only [uu, vv, tp]
  rw [show x * q ^ 2 = x * q * q by ring]

lemma vv_succ (q a : ℂ) (k : ℕ) (x : ℂ) : vv q a (k + 1) x = uu q a k (x * q) := rfl

lemma alpha_succ (q a : ℂ) (k : ℕ) (x : ℂ) :
    alpha q a (k + 1) x = rVal * alpha q a k (x * q) + x * q * uu q a k (x * q) := by
  simp only [alpha]
  rw [uu_succ, vv_succ]
  linear_combination (-uu q a k (x * q)) * rVal_add_sVal + vv q a k (x * q) * rVal_mul_sVal

lemma beta_succ (q a : ℂ) (k : ℕ) (x : ℂ) :
    beta q a (k + 1) x = sVal * beta q a k (x * q) + x * q * uu q a k (x * q) := by
  simp only [beta]
  rw [uu_succ, vv_succ]
  linear_combination (-uu q a k (x * q)) * rVal_add_sVal + vv q a k (x * q) * rVal_mul_sVal

lemma uu_eq_modes (q a : ℂ) (k : ℕ) (x : ℂ) :
    (rVal - sVal) * uu q a k x = rVal * alpha q a k x - sVal * beta q a k x := by
  simp only [alpha, beta]; ring

lemma alpha_succ_zero (q a : ℂ) (k : ℕ) :
    alpha q a (k + 1) 0 = rVal * alpha q a k 0 := by
  rw [alpha_succ]; simp

lemma beta_succ_zero (q a : ℂ) (k : ℕ) :
    beta q a (k + 1) 0 = sVal * beta q a k 0 := by
  rw [beta_succ]; simp

/-- The positive constant `‖rVal - sVal‖`. -/
noncomputable def cc : ℝ := ‖rVal - sVal‖

lemma cc_pos : 0 < cc := norm_pos_iff.mpr (sub_ne_zero.mpr rVal_ne_sVal)

lemma norm_uu_le (q a : ℂ) (k : ℕ) (x : ℂ) :
    ‖uu q a k x‖ ≤ (‖alpha q a k x‖ + ‖beta q a k x‖) / cc := by
  rw [le_div_iff₀ cc_pos]
  have h := congrArg norm (uu_eq_modes q a k x)
  rw [norm_mul] at h
  calc ‖uu q a k x‖ * cc = ‖rVal * alpha q a k x - sVal * beta q a k x‖ := by
        rw [← h, cc, mul_comm]
    _ ≤ ‖rVal * alpha q a k x‖ + ‖sVal * beta q a k x‖ := norm_sub_le _ _
    _ = ‖alpha q a k x‖ + ‖beta q a k x‖ := by
        rw [norm_mul, norm_mul, rVal_norm_one, sVal_norm_one, one_mul, one_mul]

/-- Partial geometric sums `S k = ‖q‖ + ... + ‖q‖ ^ k`, via `S (k+1) = ‖q‖ (1 + S k)`. -/
noncomputable def SS (q : ℂ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ‖q‖ * (1 + SS q k)

lemma SS_nonneg (q : ℂ) : ∀ k, 0 ≤ SS q k
  | 0 => le_refl _
  | k + 1 => mul_nonneg (norm_nonneg q) (by linarith [SS_nonneg q k])

/-- `R = ‖q‖ / (1 - ‖q‖)`. -/
noncomputable def RR (q : ℂ) : ℝ := ‖q‖ / (1 - ‖q‖)

lemma RR_nonneg (q : ℂ) (hq : ‖q‖ < 1) : 0 ≤ RR q :=
  div_nonneg (norm_nonneg q) (by linarith)

lemma norm_mul_RR_add (q : ℂ) (hq : ‖q‖ < 1) : ‖q‖ * (1 + RR q) = RR q := by
  have h : (1 - ‖q‖) ≠ 0 := by linarith
  simp only [RR]; field_simp; ring

lemma SS_le_RR (q : ℂ) (hq : ‖q‖ < 1) : ∀ k, SS q k ≤ RR q
  | 0 => RR_nonneg q hq
  | k + 1 => by
      have ih := SS_le_RR q hq k
      calc SS q (k + 1) = ‖q‖ * (1 + SS q k) := rfl
        _ ≤ ‖q‖ * (1 + RR q) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg q); linarith
        _ = RR q := norm_mul_RR_add q hq

/-- Mode norm. -/
noncomputable def NN (q a : ℂ) (k : ℕ) (x : ℂ) : ℝ := ‖alpha q a k x‖ + ‖beta q a k x‖

lemma NN_zero_le (q a : ℂ) (hq : ‖q‖ < 1) (x : ℂ) (hx : ‖x‖ ≤ 1) :
    NN q a 0 x ≤ 2 * (3 + ‖a‖) := by
  have hxq : ‖x * q‖ ≤ 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg q]
  have ha : alpha q a 0 x = 1 + x * q + a - sVal := by simp [alpha, uu, vv, tp]
  have hb : beta q a 0 x = 1 + x * q + a - rVal := by simp [beta, uu, vv, tp]
  have h1 : ‖alpha q a 0 x‖ ≤ 3 + ‖a‖ := by
    rw [ha]
    calc ‖1 + x * q + a - sVal‖ ≤ ‖1 + x * q + a‖ + ‖sVal‖ := norm_sub_le _ _
      _ ≤ ‖1 + x * q‖ + ‖a‖ + ‖sVal‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖x * q‖ + ‖a‖ + ‖sVal‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 3 + ‖a‖ := by rw [norm_one, sVal_norm_one]; linarith
  have h2 : ‖beta q a 0 x‖ ≤ 3 + ‖a‖ := by
    rw [hb]
    calc ‖1 + x * q + a - rVal‖ ≤ ‖1 + x * q + a‖ + ‖rVal‖ := norm_sub_le _ _
      _ ≤ ‖1 + x * q‖ + ‖a‖ + ‖rVal‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖x * q‖ + ‖a‖ + ‖rVal‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 3 + ‖a‖ := by rw [norm_one, rVal_norm_one]; linarith
  simp only [NN]; linarith

/-- Growth of the mode norm: `NN k x ≤ M exp(κ ‖x‖ S k)` with `κ = 2 / cc`. -/
lemma NN_le_exp (q a : ℂ) (hq : ‖q‖ < 1) :
    ∀ k (x : ℂ), ‖x‖ ≤ 1 →
      NN q a k x ≤ 2 * (3 + ‖a‖) * Real.exp (2 / cc * ‖x‖ * SS q k) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [SS, mul_zero, Real.exp_zero, mul_one]
    exact NN_zero_le q a hq x hx
  | succ k ih =>
    intro x hx
    have hxq : ‖x * q‖ ≤ 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg q]
    have hih := ih (x * q) hxq
    have hu := norm_uu_le q a k (x * q)
    set u := uu q a k (x * q)
    set N := NN q a k (x * q) with hN
    have hNnn : 0 ≤ N := by simp only [hN, NN]; positivity
    have hc := cc_pos
    -- one step
    have hstep : NN q a (k + 1) x ≤ N + 2 * (‖x‖ * ‖q‖) * ‖u‖ := by
      simp only [NN, alpha_succ, beta_succ]
      have e1 : ‖rVal * alpha q a k (x * q) + x * q * u‖
          ≤ ‖alpha q a k (x * q)‖ + ‖x‖ * ‖q‖ * ‖u‖ := by
        calc _ ≤ ‖rVal * alpha q a k (x * q)‖ + ‖x * q * u‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, rVal_norm_one, one_mul, norm_mul, norm_mul]
      have e2 : ‖sVal * beta q a k (x * q) + x * q * u‖
          ≤ ‖beta q a k (x * q)‖ + ‖x‖ * ‖q‖ * ‖u‖ := by
        calc _ ≤ ‖sVal * beta q a k (x * q)‖ + ‖x * q * u‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, sVal_norm_one, one_mul, norm_mul, norm_mul]
      have : N = ‖alpha q a k (x * q)‖ + ‖beta q a k (x * q)‖ := by simp only [hN, NN]
      linarith
    have hu' : ‖u‖ ≤ N / cc := by simpa [hN, NN] using hu
    have hstep2 : NN q a (k + 1) x ≤ N * (1 + 2 / cc * (‖x‖ * ‖q‖)) := by
      have : 2 * (‖x‖ * ‖q‖) * ‖u‖ ≤ 2 * (‖x‖ * ‖q‖) * (N / cc) :=
        mul_le_mul_of_nonneg_left hu' (by positivity)
      calc NN q a (k + 1) x ≤ N + 2 * (‖x‖ * ‖q‖) * (N / cc) := by linarith
        _ = N * (1 + 2 / cc * (‖x‖ * ‖q‖)) := by field_simp
    have hexp : 1 + 2 / cc * (‖x‖ * ‖q‖) ≤ Real.exp (2 / cc * (‖x‖ * ‖q‖)) := by
      have := Real.add_one_le_exp (2 / cc * (‖x‖ * ‖q‖)); linarith
    have hpos : 0 ≤ 1 + 2 / cc * (‖x‖ * ‖q‖) := by positivity
    calc NN q a (k + 1) x ≤ N * (1 + 2 / cc * (‖x‖ * ‖q‖)) := hstep2
      _ ≤ 2 * (3 + ‖a‖) * Real.exp (2 / cc * ‖x * q‖ * SS q k)
            * Real.exp (2 / cc * (‖x‖ * ‖q‖)) := by
          apply mul_le_mul hih hexp hpos (by positivity)
      _ = 2 * (3 + ‖a‖) * Real.exp (2 / cc * ‖x‖ * SS q (k + 1)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          simp only [SS, norm_mul]; ring

/-- Uniform mode bound `B` for `‖x‖ ≤ 1`. -/
noncomputable def BB (q a : ℂ) : ℝ := 2 * (3 + ‖a‖) * Real.exp (2 / cc * RR q)

lemma NN_le_BB (q a : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (x : ℂ) (hx : ‖x‖ ≤ 1) :
    NN q a k x ≤ BB q a := by
  refine (NN_le_exp q a hq k x hx).trans ?_
  simp only [BB]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hc := cc_pos
  have h1 : ‖x‖ * SS q k ≤ RR q := by
    calc ‖x‖ * SS q k ≤ 1 * SS q k :=
          mul_le_mul_of_nonneg_right hx (SS_nonneg q k)
      _ ≤ RR q := by rw [one_mul]; exact SS_le_RR q hq k
  calc 2 / cc * ‖x‖ * SS q k = 2 / cc * (‖x‖ * SS q k) := by ring
    _ ≤ 2 / cc * RR q := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma BB_nonneg (q a : ℂ) : 0 ≤ BB q a := by simp only [BB]; positivity

lemma norm_uu_le_BB (q a : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (x : ℂ) (hx : ‖x‖ ≤ 1) :
    ‖uu q a k x‖ ≤ BB q a / cc :=
  (norm_uu_le q a k x).trans
    (div_le_div_of_nonneg_right (NN_le_BB q a hq k x hx) cc_pos.le)

/-- The error constant `T = 1 + R B / cc`. -/
noncomputable def TT (q a : ℂ) : ℝ := 1 + RR q * BB q a / cc

lemma TT_step (q a : ℂ) (hq : ‖q‖ < 1) :
    ‖q‖ * TT q a + ‖q‖ * (BB q a / cc) ≤ TT q a := by
  have h := norm_mul_RR_add q hq
  have hc := cc_pos
  have hB := BB_nonneg q a
  simp only [TT]
  have e : ‖q‖ * (1 + RR q * BB q a / cc) + ‖q‖ * (BB q a / cc)
      = ‖q‖ + ‖q‖ * (1 + RR q) * (BB q a / cc) := by ring
  rw [e, h]
  have : RR q * (BB q a / cc) = RR q * BB q a / cc := by ring
  linarith

lemma alpha_err (q a : ℂ) (hq : ‖q‖ < 1) :
    ∀ k (x : ℂ), ‖x‖ ≤ 1 → ‖alpha q a k x - alpha q a k 0‖ ≤ TT q a * ‖x‖ := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have : alpha q a 0 x - alpha q a 0 0 = x * q := by simp [alpha, uu, vv, tp]
    rw [this, norm_mul]
    have hT : 1 ≤ TT q a := by
      simp only [TT]
      have := RR_nonneg q hq; have := BB_nonneg q a; have := cc_pos
      have : 0 ≤ RR q * BB q a / cc := by positivity
      linarith
    nlinarith [norm_nonneg x, norm_nonneg q]
  | succ k ih =>
    intro x hx
    have hxq : ‖x * q‖ ≤ 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg q]
    have hih := ih (x * q) hxq
    have hu := norm_uu_le_BB q a hq k (x * q) hxq
    have e : alpha q a (k + 1) x - alpha q a (k + 1) 0
        = rVal * (alpha q a k (x * q) - alpha q a k 0) + x * q * uu q a k (x * q) := by
      rw [alpha_succ, alpha_succ_zero]; ring
    rw [e]
    have hstep := TT_step q a hq
    calc ‖rVal * (alpha q a k (x * q) - alpha q a k 0) + x * q * uu q a k (x * q)‖
        ≤ ‖alpha q a k (x * q) - alpha q a k 0‖ + ‖x‖ * ‖q‖ * ‖uu q a k (x * q)‖ := by
          calc _ ≤ ‖rVal * (alpha q a k (x * q) - alpha q a k 0)‖
                    + ‖x * q * uu q a k (x * q)‖ := norm_add_le _ _
            _ = _ := by rw [norm_mul, rVal_norm_one, one_mul, norm_mul, norm_mul]
      _ ≤ TT q a * (‖x‖ * ‖q‖) + ‖x‖ * ‖q‖ * (BB q a / cc) := by
          rw [norm_mul] at hih
          gcongr
      _ = ‖x‖ * (‖q‖ * TT q a + ‖q‖ * (BB q a / cc)) := by ring
      _ ≤ ‖x‖ * TT q a := mul_le_mul_of_nonneg_left hstep (norm_nonneg x)
      _ = TT q a * ‖x‖ := by ring

lemma beta_err (q a : ℂ) (hq : ‖q‖ < 1) :
    ∀ k (x : ℂ), ‖x‖ ≤ 1 → ‖beta q a k x - beta q a k 0‖ ≤ TT q a * ‖x‖ := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have : beta q a 0 x - beta q a 0 0 = x * q := by simp [beta, uu, vv, tp]
    rw [this, norm_mul]
    have hT : 1 ≤ TT q a := by
      simp only [TT]
      have := RR_nonneg q hq; have := BB_nonneg q a; have := cc_pos
      have : 0 ≤ RR q * BB q a / cc := by positivity
      linarith
    nlinarith [norm_nonneg x, norm_nonneg q]
  | succ k ih =>
    intro x hx
    have hxq : ‖x * q‖ ≤ 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg q]
    have hih := ih (x * q) hxq
    have hu := norm_uu_le_BB q a hq k (x * q) hxq
    have e : beta q a (k + 1) x - beta q a (k + 1) 0
        = sVal * (beta q a k (x * q) - beta q a k 0) + x * q * uu q a k (x * q) := by
      rw [beta_succ, beta_succ_zero]; ring
    rw [e]
    have hstep := TT_step q a hq
    calc ‖sVal * (beta q a k (x * q) - beta q a k 0) + x * q * uu q a k (x * q)‖
        ≤ ‖beta q a k (x * q) - beta q a k 0‖ + ‖x‖ * ‖q‖ * ‖uu q a k (x * q)‖ := by
          calc _ ≤ ‖sVal * (beta q a k (x * q) - beta q a k 0)‖
                    + ‖x * q * uu q a k (x * q)‖ := norm_add_le _ _
            _ = _ := by rw [norm_mul, sVal_norm_one, one_mul, norm_mul, norm_mul]
      _ ≤ TT q a * (‖x‖ * ‖q‖) + ‖x‖ * ‖q‖ * (BB q a / cc) := by
          rw [norm_mul] at hih
          gcongr
      _ = ‖x‖ * (‖q‖ * TT q a + ‖q‖ * (BB q a / cc)) := by ring
      _ ≤ ‖x‖ * TT q a := mul_le_mul_of_nonneg_left hstep (norm_nonneg x)
      _ = TT q a * ‖x‖ := by ring

/-- **Uniform remainder bound** (dot's estimate, with an explicit constant). -/
theorem tp_uniform_bound (q a : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (x : ℂ), ‖x‖ ≤ 1 →
      ‖tp q a k x - tp q a k 0‖ ≤ C * ‖x‖ := by
  have hc := cc_pos
  have hT : 0 ≤ TT q a := by
    simp only [TT]
    have := RR_nonneg q hq; have := BB_nonneg q a
    positivity
  refine ⟨2 * TT q a / cc, by positivity, ?_⟩
  intro k x hx
  cases k with
  | zero => simp [tp]; positivity
  | succ k =>
    have hmodes : (rVal - sVal) * (uu q a k x - uu q a k 0)
        = rVal * (alpha q a k x - alpha q a k 0) - sVal * (beta q a k x - beta q a k 0) := by
      rw [mul_sub, uu_eq_modes, uu_eq_modes]; ring
    have h := congrArg norm hmodes
    rw [norm_mul] at h
    have hA := alpha_err q a hq k x hx
    have hB := beta_err q a hq k x hx
    have key : cc * ‖uu q a k x - uu q a k 0‖ ≤ 2 * TT q a * ‖x‖ := by
      calc cc * ‖uu q a k x - uu q a k 0‖
          = ‖rVal * (alpha q a k x - alpha q a k 0) - sVal * (beta q a k x - beta q a k 0)‖ := h
        _ ≤ ‖rVal * (alpha q a k x - alpha q a k 0)‖
              + ‖sVal * (beta q a k x - beta q a k 0)‖ := norm_sub_le _ _
        _ = ‖alpha q a k x - alpha q a k 0‖ + ‖beta q a k x - beta q a k 0‖ := by
            rw [norm_mul, norm_mul, rVal_norm_one, sVal_norm_one, one_mul, one_mul]
        _ ≤ 2 * TT q a * ‖x‖ := by linarith
    have : ‖uu q a k x - uu q a k 0‖ ≤ 2 * TT q a / cc * ‖x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    simpa [uu] using this

/-- The constant terms are determined by `k % 6`. -/
lemma tp_zero_mod (q a : ℂ) (k : ℕ) : tp q a k 0 = tp q a (k % 6) 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 6 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 6 := ⟨k - 6, by omega⟩
      rw [tp_zero_periodic, ih n (by omega), Nat.add_mod_right]

/-- For `a ≠ 0, -1` the constant terms are bounded away from zero. -/
lemma tp_zero_lower (q a : ℂ) (k : ℕ) :
    min 1 (min ‖a‖ ‖1 + a‖) ≤ ‖tp q a k 0‖ := by
  rw [tp_zero_mod]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tp_zero_values q a
  have hlt : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : k % 6
  · rw [h0, norm_one]; exact min_le_left _ _
  · rw [h1]; exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [h2]; exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [h3, norm_neg, norm_one]; exact min_le_left _ _
  · rw [h4, show (-1 - a : ℂ) = -(1 + a) by ring, norm_neg]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [h5, norm_neg]; exact (min_le_right _ _).trans (min_le_left _ _)

/-- **Generic large-`j` regime**: for `a ≠ 0, -1`, eventually in `j`,
`tp q a k (q ^ j) ≠ 0` for every gap `k`. -/
theorem tp_eventually_ne_generic (q a : ℂ) (hq : ‖q‖ < 1) (ha0 : a ≠ 0) (ha1 : a ≠ -1) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, tp q a k (q ^ j) ≠ 0 := by
  obtain ⟨C, hC0, hC⟩ := tp_uniform_bound q a hq
  set m0 := min 1 (min ‖a‖ ‖1 + a‖) with hm0
  have hm0pos : 0 < m0 := by
    have h1 : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have h2 : 0 < ‖1 + a‖ := norm_pos_iff.mpr (by
      intro h; apply ha1; linear_combination h)
    simp only [hm0]; exact lt_min one_pos (lt_min h1 h2)
  have hε : 0 < min 1 (m0 / (C + 1)) := lt_min one_pos (by positivity)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj k
  have hx : ‖q ^ j‖ = ‖q‖ ^ j := norm_pow q j
  have hx1 : ‖q ^ j‖ ≤ 1 := by rw [hx]; exact (hj.le.trans (min_le_left _ _))
  have hx2 : ‖q ^ j‖ < m0 / (C + 1) := by rw [hx]; exact hj.trans_le (min_le_right _ _)
  have hbound := hC k (q ^ j) hx1
  have hlow := tp_zero_lower q a k
  intro hzero
  rw [hzero, zero_sub, norm_neg] at hbound
  have : C * ‖q ^ j‖ < m0 := by
    have hCx : C * ‖q ^ j‖ ≤ (C + 1) * ‖q ^ j‖ := by nlinarith [norm_nonneg (q ^ j)]
    have : (C + 1) * ‖q ^ j‖ < m0 := by
      rw [lt_div_iff₀ (by positivity)] at hx2; linarith
    linarith
  linarith

end RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowBound


