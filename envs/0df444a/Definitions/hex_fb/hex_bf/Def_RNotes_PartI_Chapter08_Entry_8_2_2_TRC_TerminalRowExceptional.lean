-- Prove2me | Definitions.hex_fb.hex_bf.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowExceptional
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowExceptional
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:35:16.992548+00:00
-- url     : https://prove2.me/theorems/fbbf73df-f1b9-54c6-adf2-4260967beb0f
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowExceptional
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowExceptional` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowExceptional of the rnote repository at 10f18208.

import Definitions.hex_ad.hex_ce.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowBound

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.2.2: second-order remainder for the normalized terminal row

dot's design §2b–2c (rnote branch research-dot/rnote-collaboration-20261001 @7ad1dda43d):
`‖tp q a k x - tp q a k 0 - lin q a k * x‖ ≤ C₂ ‖x‖ ^ 2` uniformly in `k`, where `lin q a k`
is the linear coefficient, defined by the differentiated recurrence.  Same two-mode method as
`Entry_8_2_2_TRC_TerminalRowBound`.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowExceptional

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowBound

/-- Linear coefficient of `tp q a k` at `0` (differentiated recurrence). -/
noncomputable def lin (q a : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => q
  | k + 2 => q * tp q a (k + 1) 0 + q * lin q a (k + 1) - q ^ 2 * lin q a k

/-- Linear coefficient of the `rVal` mode. -/
noncomputable def la (q a : ℂ) (k : ℕ) : ℂ := lin q a (k + 1) - sVal * (q * lin q a k)
/-- Linear coefficient of the `sVal` mode. -/
noncomputable def lb (q a : ℂ) (k : ℕ) : ℂ := lin q a (k + 1) - rVal * (q * lin q a k)

lemma la_succ (q a : ℂ) (k : ℕ) :
    la q a (k + 1) = rVal * q * la q a k + q * uu q a k 0 := by
  simp only [la, lin, uu]
  linear_combination (-(q * lin q a (k + 1))) * rVal_add_sVal
    + (q ^ 2 * lin q a k) * rVal_mul_sVal

lemma lb_succ (q a : ℂ) (k : ℕ) :
    lb q a (k + 1) = sVal * q * lb q a k + q * uu q a k 0 := by
  simp only [lb, lin, uu]
  linear_combination (-(q * lin q a (k + 1))) * rVal_add_sVal
    + (q ^ 2 * lin q a k) * rVal_mul_sVal

/-- Second-order error of the `rVal` mode. -/
noncomputable def Ea (q a : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  alpha q a k x - alpha q a k 0 - la q a k * x
/-- Second-order error of the `sVal` mode. -/
noncomputable def Eb (q a : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  beta q a k x - beta q a k 0 - lb q a k * x

lemma Ea_zero (q a : ℂ) (x : ℂ) : Ea q a 0 x = 0 := by
  simp [Ea, alpha, uu, vv, tp, la, lin]; ring

lemma Eb_zero (q a : ℂ) (x : ℂ) : Eb q a 0 x = 0 := by
  simp [Eb, beta, uu, vv, tp, lb, lin]; ring

lemma Ea_succ (q a : ℂ) (k : ℕ) (x : ℂ) :
    Ea q a (k + 1) x = rVal * Ea q a k (x * q) + x * q * (uu q a k (x * q) - uu q a k 0) := by
  simp only [Ea]
  rw [alpha_succ, alpha_succ_zero, la_succ]; ring

lemma Eb_succ (q a : ℂ) (k : ℕ) (x : ℂ) :
    Eb q a (k + 1) x = sVal * Eb q a k (x * q) + x * q * (uu q a k (x * q) - uu q a k 0) := by
  simp only [Eb]
  rw [beta_succ, beta_succ_zero, lb_succ]; ring

/-- Mode-error propagation: if `E (k+1) x = ω E k (xq) + x q d k (xq)` with `‖ω‖ = 1`,
`E 0 = 0` and `‖d k y‖ ≤ C ‖y‖`, then `‖E k x‖ ≤ C/(1-‖q‖²) ‖x‖²`. -/
lemma mode_err (q : ℂ) (hq : ‖q‖ < 1) (ω : ℂ) (hω : ‖ω‖ = 1) (C : ℝ) (hC : 0 ≤ C)
    (E : ℕ → ℂ → ℂ) (d : ℕ → ℂ → ℂ) (h0 : ∀ x, E 0 x = 0)
    (hs : ∀ k x, E (k + 1) x = ω * E k (x * q) + x * q * d k (x * q))
    (hd : ∀ k y, ‖y‖ ≤ 1 → ‖d k y‖ ≤ C * ‖y‖) :
    ∀ k x, ‖x‖ ≤ 1 → ‖E k x‖ ≤ C / (1 - ‖q‖ ^ 2) * ‖x‖ ^ 2 := by
  have hq2 : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  have hden : 0 < 1 - ‖q‖ ^ 2 := by linarith
  set T := C / (1 - ‖q‖ ^ 2) with hT
  have hT0 : 0 ≤ T := div_nonneg hC hden.le
  have hTeq : T * (1 - ‖q‖ ^ 2) = C := by rw [hT]; field_simp
  have hstep : ‖q‖ ^ 2 * T + C * ‖q‖ ^ 2 ≤ T := by
    have : C * ‖q‖ ^ 2 ≤ C := by nlinarith [sq_nonneg ‖q‖]
    nlinarith
  intro k
  induction k with
  | zero => intro x _; rw [h0, norm_zero]; positivity
  | succ k ih =>
    intro x hx
    have hxq : ‖x * q‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg q]
    have hi := ih (x * q) hxq
    have hdd := hd k (x * q) hxq
    rw [hs]
    rw [norm_mul] at hi hdd
    calc ‖ω * E k (x * q) + x * q * d k (x * q)‖
        ≤ ‖E k (x * q)‖ + ‖x‖ * ‖q‖ * ‖d k (x * q)‖ := by
          calc _ ≤ ‖ω * E k (x * q)‖ + ‖x * q * d k (x * q)‖ := norm_add_le _ _
            _ = _ := by rw [norm_mul, hω, one_mul, norm_mul, norm_mul]
      _ ≤ T * (‖x‖ * ‖q‖) ^ 2 + ‖x‖ * ‖q‖ * (C * (‖x‖ * ‖q‖)) := by
          gcongr
      _ = ‖x‖ ^ 2 * (‖q‖ ^ 2 * T + C * ‖q‖ ^ 2) := by ring
      _ ≤ ‖x‖ ^ 2 * T := mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
      _ = T * ‖x‖ ^ 2 := by ring

/-- **Second-order remainder** (dot §2b–2c): uniformly in `k`,
`‖tp q a k x - tp q a k 0 - lin q a k * x‖ ≤ C₂ ‖x‖²` for `‖x‖ ≤ 1`. -/
theorem tp_second_order (q a : ℂ) (hq : ‖q‖ < 1) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (k : ℕ) (x : ℂ), ‖x‖ ≤ 1 →
      ‖tp q a k x - tp q a k 0 - lin q a k * x‖ ≤ C₂ * ‖x‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := tp_uniform_bound q a hq
  have hdu : ∀ k (y : ℂ), ‖y‖ ≤ 1 → ‖uu q a k y - uu q a k 0‖ ≤ C * ‖y‖ :=
    fun k y hy => by simpa [uu] using hC (k + 1) y hy
  have hq2 : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  have hden : 0 < 1 - ‖q‖ ^ 2 := by linarith
  have hA := mode_err q hq rVal rVal_norm_one C hC0 (Ea q a) (fun k y => uu q a k y - uu q a k 0)
    (Ea_zero q a) (Ea_succ q a) hdu
  have hB := mode_err q hq sVal sVal_norm_one C hC0 (Eb q a) (fun k y => uu q a k y - uu q a k 0)
    (Eb_zero q a) (Eb_succ q a) hdu
  have hc := cc_pos
  set T := C / (1 - ‖q‖ ^ 2)
  have hT0 : 0 ≤ T := div_nonneg hC0 hden.le
  refine ⟨2 * T / cc, by positivity, ?_⟩
  intro k x hx
  cases k with
  | zero => simp [tp, lin]; positivity
  | succ k =>
    have hlin : (rVal - sVal) * lin q a (k + 1) = rVal * la q a k - sVal * lb q a k := by
      simp only [la, lb]; ring
    have hmodes : (rVal - sVal) * (uu q a k x - uu q a k 0 - lin q a (k + 1) * x)
        = rVal * Ea q a k x - sVal * Eb q a k x := by
      have h1 := uu_eq_modes q a k x
      have h2 := uu_eq_modes q a k 0
      simp only [Ea, Eb]
      linear_combination h1 - h2 - x * hlin
    have h := congrArg norm hmodes
    rw [norm_mul] at h
    have hA' := hA k x hx
    have hB' := hB k x hx
    have key : cc * ‖uu q a k x - uu q a k 0 - lin q a (k + 1) * x‖ ≤ 2 * T * ‖x‖ ^ 2 := by
      calc cc * ‖uu q a k x - uu q a k 0 - lin q a (k + 1) * x‖
          = ‖rVal * Ea q a k x - sVal * Eb q a k x‖ := h
        _ ≤ ‖rVal * Ea q a k x‖ + ‖sVal * Eb q a k x‖ := norm_sub_le _ _
        _ = ‖Ea q a k x‖ + ‖Eb q a k x‖ := by
            rw [norm_mul, norm_mul, rVal_norm_one, sVal_norm_one, one_mul, one_mul]
        _ ≤ 2 * T * ‖x‖ ^ 2 := by linarith
    have : ‖uu q a k x - uu q a k 0 - lin q a (k + 1) * x‖ ≤ 2 * T / cc * ‖x‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    simpa [uu] using this

end RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowExceptional


