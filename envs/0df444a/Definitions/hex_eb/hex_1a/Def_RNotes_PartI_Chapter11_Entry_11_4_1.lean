-- Prove2me | Definitions.hex_eb.hex_1a.Def_RNotes_PartI_Chapter11_Entry_11_4_1
-- name    : RNotes_PartI_Chapter11_Entry_11_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:07:56.786379+00:00
-- url     : https://prove2.me/theorems/eb1a998c-f4f7-5a0c-828d-36041bed4c31
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_4_1
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_4_1 of the rnote repository at 70aab5fc.

import Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
import Definitions.hex_24.hex_11.Def_RNotes_PartI_Chapter11_Entry_11_4_1_RogersSelberg

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.4.1

Andrews--Berndt, printed p. 256, one-based PDF p. 260 (lost notebook p. 24).
`f(a,b) = ∑_{n∈ℤ} a^{n(n+1)/2} b^{n(n-1)/2}` (Ramanujan's theta function,
(1.1.5) of Chapter 1; Lean: `RNotes.PartI.Chapter11.theta`).

Verbatim transcription of the printed displays (from the rendered page),
`|q| < 1`, with `q^{1/2} = r`, `r^2 = q`:

* (11.4.1)  `∑_{n≥0} q^{2n(n+1)} / ((-q;q^2)_n (q^4;q^4)_n)     = f(-q^{5/2}, -q)   / (q^2;q^2)_∞`
* (11.4.2)  `∑_{n≥0} q^{2n^2} / ((-q;q^2)_n (q^4;q^4)_n)        = f(-q^2, -q^{3/2}) / (q^2;q^2)_∞`
* (11.4.3)  `∑_{n≥0} q^{2n(n+1)} / ((-q;q^2)_{n+1} (q^4;q^4)_n) = f(-q^3, -q^{1/2}) / (q^2;q^2)_∞`

These are `Entry_11_4_1.part01`--`part03` of `Statements` (verbatim, the
square root carried explicitly as `r`).

## Numerical verdict: the printed displays are FALSE

mpmath, 40 digits, q = 0.31+0.22i, -0.45+0.1i, 0.5-0.3i, 0.1, for both
square roots `r = ±√q`: the residuals are of order `10^{-2}`--`1`
(e.g. at `q = 0.1`, `r = √q`: 0.094, 0.041, 0.219).  So no branch of the
square root rescues them.

With the theta arguments written with `q` replaced by `q^2` -- i.e.
`f(-q^5,-q^2)`, `f(-q^4,-q^3)`, `f(-q^6,-q)` -- the three identities hold
(residuals `< 2e-40` at the same points); these are the Rogers--Selberg
mod-7 identities (Slater (32)--(34)) that the book cites:
`f(-q^5,-q^2) = (q^2,q^5,q^7;q^7)_∞`, etc. by Jacobi's triple product.
So the printed RHS appears to be a misprint (half-integral exponents where
the integral ones `q^5, q^2`, ... are meant).

Below: `literalStatement` records the printed displays verbatim, and
`not_literalStatement` proves it false (fully formal): the left side of
(11.4.3) does not depend on the square root, so the display would force
`f(-q^3,-r) = f(-q^3,r)` for `q = 1/16`, `r = ±1/4`; the difference of the two
theta series is `2r + (error)` with `‖error‖ ≤ 5/24 < 1/2 = ‖2r‖`.
`corrected_part0k` state the corrected, numerically verified identities
(proofs left open).
-/

namespace RNotes.PartI.Chapter11.Entry_11_4_1

open RNotes

/-- The three printed displays (11.4.1)--(11.4.3), verbatim. Numerically FALSE. -/
def literalStatement : Prop :=
  (∀ q r : ℂ, part01 q r) ∧ (∀ q r : ℂ, part02 q r) ∧ (∀ q r : ℂ, part03 q r)

/-- Corrected (11.4.1): `f(-q^5,-q^2)` in place of the printed `f(-q^{5/2},-q)`. -/
theorem corrected_part01 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n * (n + 1)) /
      (poch (-q) (q ^ 2) n * poch (q ^ 4) (q ^ 4) n)) =
      theta (-(q ^ 5)) (-(q ^ 2)) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  exact Entry_11_4_1_RogersSelberg.first q hq

/-- Corrected (11.4.2): `f(-q^4,-q^3)` in place of the printed `f(-q^2,-q^{3/2})`. -/
theorem corrected_part02 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n ^ 2) /
      (poch (-q) (q ^ 2) n * poch (q ^ 4) (q ^ 4) n)) =
      theta (-(q ^ 4)) (-(q ^ 3)) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  exact Entry_11_4_1_RogersSelberg.middle q hq

/-- Corrected (11.4.3): `f(-q^6,-q)` in place of the printed `f(-q^3,-q^{1/2})`. -/
theorem corrected_part03 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n * (n + 1)) /
      (poch (-q) (q ^ 2) (n + 1) * poch (q ^ 4) (q ^ 4) n)) =
      theta (-(q ^ 6)) (-q) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  exact Entry_11_4_1_RogersSelberg.third q hq


/-! ## The literal printed statement is false -/

private lemma T_spec (n : ℤ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_succ_self n).two_dvd

private lemma S_spec (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have h : Even (n * (n - 1)) := by
    have := Int.even_mul_succ_self (n - 1)
    rw [sub_add_cancel, mul_comm] at this
    exact this
  exact Int.mul_ediv_cancel' h.two_dvd

/-- Norm of a theta term with `‖a‖ = ρ^6`, `‖b‖ = ρ`, written with a natural exponent. -/
private lemma term_norm_le (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (a b : ℂ)
    (ha : ‖a‖ = ρ ^ 6) (hb : ‖b‖ = ρ) (n : ℤ) :
    ‖a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)‖ ≤ ρ ^ (n.natAbs ^ 2) := by
  have hT := T_spec n
  have hS := S_spec n
  set T := n * (n + 1) / 2
  set S := n * (n - 1) / 2
  have hT0 : 0 ≤ T := by nlinarith [sq_nonneg n, sq_nonneg (n + 1)]
  have hS0 : 0 ≤ S := by nlinarith [sq_nonneg n, sq_nonneg (n - 1)]
  rw [norm_mul, norm_zpow, norm_zpow, ha, hb, ← zpow_natCast, ← zpow_mul,
    ← zpow_add₀ hρ0.ne', ← zpow_natCast]
  apply zpow_le_zpow_right_of_le_one₀ hρ0 hρ1
  have : ((n.natAbs ^ 2 : ℕ) : ℤ) = n * n := by
    push_cast; rw [sq_abs]; ring
  rw [this]
  push_cast
  nlinarith

/-- The two-root difference for the printed (11.4.3) right side, at `r = 1/4`. -/
private lemma theta_diff_ne :
    theta (-(((1 / 4 : ℂ) ^ 2) ^ 3)) (-(1 / 4 : ℂ)) ≠
      theta (-(((1 / 4 : ℂ) ^ 2) ^ 3)) (-(-(1 / 4 : ℂ))) := by
  set a : ℂ := -(((1 / 4 : ℂ) ^ 2) ^ 3)
  set b : ℂ := -(1 / 4 : ℂ)
  have ha : ‖a‖ = (1 / 4 : ℝ) ^ 6 := by
    simp only [a, norm_neg, norm_pow, norm_div, norm_one]; norm_num
  have hb : ‖b‖ = (1 / 4 : ℝ) := by simp only [b, norm_neg, norm_div, norm_one]; norm_num
  have hb' : ‖-b‖ = (1 / 4 : ℝ) := by rw [norm_neg, hb]
  set tp : ℤ → ℂ := fun n => a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)
  set tm : ℤ → ℂ := fun n => a ^ (n * (n + 1) / 2) * (-b) ^ (n * (n - 1) / 2)
  -- geometric majorant
  have hgeo : ∀ c : ℝ, HasSum (fun n : ℤ => c * (1 / 4 : ℝ) ^ n.natAbs) (c * (4 / 3) + c * (1 / 3)) := by
    intro c
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left c
      have e : (fun n : ℕ => c * (1 / 4 : ℝ) ^ ((n : ℤ).natAbs)) = fun n => c * (1 / 4 : ℝ) ^ n := by
        funext n; simp
      rw [e]; convert this using 1 <;> (try rfl); norm_num
    · have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (c * (1 / 4))
      have e : (fun n : ℕ => c * (1 / 4 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) =
          fun n => c * (1 / 4) * (1 / 4 : ℝ) ^ n := by
        funext n
        rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ]; ring
      rw [e]; convert this using 1 <;> (try rfl); norm_num; ring
  have hle : ∀ n : ℤ, (n.natAbs ^ 2) ≥ n.natAbs := fun n => by nlinarith [Nat.zero_le n.natAbs]
  have pow_mono : ∀ n : ℤ, (1 / 4 : ℝ) ^ (n.natAbs ^ 2) ≤ 1 * (1 / 4 : ℝ) ^ n.natAbs := fun n => by
    rw [one_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hle n)
  have htp : Summable tp := Summable.of_norm_bounded (hgeo 1).summable fun n =>
    (term_norm_le _ (by norm_num) (by norm_num) a b ha hb n).trans (pow_mono n)
  have htm : Summable tm := Summable.of_norm_bounded (hgeo 1).summable fun n =>
    (term_norm_le _ (by norm_num) (by norm_num) a (-b) ha hb' n).trans (pow_mono n)
  -- the error after removing the `n = -1` term
  set f : ℤ → ℂ := fun n => tp n - tm n - if n = -1 then 2 * b else 0
  have hite : HasSum (fun n : ℤ => if n = -1 then 2 * b else 0) (2 * b) := hasSum_ite_eq (-1) _
  have hf : HasSum f ((∑' n, tp n) - (∑' n, tm n) - 2 * b) :=
    (htp.hasSum.sub htm.hasSum).sub hite
  have hfbound : ∀ n, ‖f n‖ ≤ (2 * (1 / 4 : ℝ) ^ 2) * (1 / 4 : ℝ) ^ n.natAbs := by
    intro n
    by_cases hsmall : n = -1 ∨ n = 0 ∨ n = 1
    · rcases hsmall with h | h | h <;> subst h <;> simp [f, tp, tm] <;> norm_num
    · push_neg at hsmall
      have hge : 2 ≤ n.natAbs := by omega
      have hfn : f n = tp n - tm n := by simp [f, hsmall.1]
      rw [hfn]
      calc ‖tp n - tm n‖ ≤ ‖tp n‖ + ‖tm n‖ := norm_sub_le _ _
        _ ≤ (1 / 4 : ℝ) ^ (n.natAbs ^ 2) + (1 / 4 : ℝ) ^ (n.natAbs ^ 2) :=
            add_le_add (term_norm_le _ (by norm_num) (by norm_num) a b ha hb n)
              (term_norm_le _ (by norm_num) (by norm_num) a (-b) ha hb' n)
        _ ≤ (1 / 4 : ℝ) ^ (2 + n.natAbs) + (1 / 4 : ℝ) ^ (2 + n.natAbs) := by
            have : (1 / 4 : ℝ) ^ (n.natAbs ^ 2) ≤ (1 / 4 : ℝ) ^ (2 + n.natAbs) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
            linarith
        _ = (2 * (1 / 4 : ℝ) ^ 2) * (1 / 4 : ℝ) ^ n.natAbs := by rw [pow_add]; ring
  have hfn : Summable fun n => ‖f n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfbound (hgeo _).summable
  have hnorm : ‖(∑' n, tp n) - (∑' n, tm n) - 2 * b‖ ≤
      (2 * (1 / 4 : ℝ) ^ 2) * (4 / 3) + (2 * (1 / 4 : ℝ) ^ 2) * (1 / 3) := by
    rw [← hf.tsum_eq]
    exact (norm_tsum_le_tsum_norm hfn).trans (hasSum_le hfbound hfn.hasSum (hgeo _))
  intro heq
  have h0 : (∑' n, tp n) - (∑' n, tm n) = 0 := by
    simp only [tp, tm]; unfold theta at heq; rw [heq, sub_self]
  rw [h0, zero_sub, norm_neg, norm_mul, hb] at hnorm
  norm_num at hnorm

/-- The printed displays (11.4.1)--(11.4.3) are false as stated: already
(11.4.3) cannot hold for both square roots `r = ±1/4` of `q = 1/16`, because
its left side does not depend on `r` while the two right sides differ. -/
theorem not_literalStatement : ¬ literalStatement := by
  rintro ⟨-, -, h3⟩
  set r : ℂ := (1 / 4 : ℂ)
  set q : ℂ := r ^ 2
  have hq : ‖q‖ < 1 := by simp only [q, r, norm_pow, norm_div, norm_one]; norm_num
  have e1 := h3 q r ⟨hq, rfl⟩
  have e2 := h3 q (-r) ⟨hq, by ring⟩
  have hP : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 := by
    apply qPochhammerInfinity_ne_zero _ _ (by rw [norm_pow]; nlinarith [norm_nonneg q])
    intro n
    unfold qPochhammerFactor
    intro h
    have h' : q ^ 2 * (q ^ 2) ^ n = 1 := by linear_combination -h
    have : ‖q ^ 2 * (q ^ 2) ^ n‖ < 1 := by
      rw [← pow_succ', ← pow_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by positivity)
    rw [h', norm_one] at this
    exact lt_irrefl _ this
  rw [e1] at e2
  have := (div_left_inj' hP).mp e2
  exact theta_diff_ne (by simpa [q, r] using this)

end RNotes.PartI.Chapter11.Entry_11_4_1


