-- Prove2me | Definitions.hex_4b.hex_bd.Def_RNotes_PartI_Chapter09_Entry_9_2_1
-- name    : RNotes_PartI_Chapter09_Entry_9_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:47:57.59807+00:00
-- url     : https://prove2.me/theorems/4bbda618-ede0-5241-bea1-d690d447e4ab
-- title:
--   Lost Notebook formalization support module PartI.Chapter09.Entry_9_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter09.Entry_9_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter09.Entry_9_2_1 of the rnote repository at 70aab5fc.

import Definitions.hex_a5.hex_6f.Def_RNotes_PartI_Chapter09_Entry_9_5_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 9.2.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed p. 224,
one-based PDF p. 230 (lost notebook p. 41).

Define (9.2.1)

    φ(a) := ∑_{n ≥ 0} a^n q^{n(n+1)/2} / (bq;q)_n.

Entry 9.2.1 (9.2.2):

    φ(a) = (b + a q) φ(a q) + 1 - b.

Hypotheses: `|q| < 1` (chapter convention) and every printed denominator
`(bq;q)_n` is nonzero.

Numerical check (mpmath, 30-40 digits, three generic complex points
`(a,b,q)`): residuals `< 1e-40`.  Verdict: TRUE.

The proof is the book's first proof: `φ(a) - bφ(aq)` has summand
`a^n q^{n(n+1)/2}(1 - bq^n)/(bq;q)_n`, and after removing the `n = 0`
term the remaining sum is `aqφ(aq)`.
-/

namespace RNotes.PartI.Chapter09.Entry_9_2_1

open RNotes
open Filter
open scoped Topology

noncomputable section

/-- The chapter convention `|q| < 1`. -/
def printedDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Every printed denominator `(bq;q)_n` is nonzero. -/
def DenominatorAdmissible (b q : ℂ) : Prop :=
  ∀ n : ℕ, Upstream.finiteQPoch (b * q) q n ≠ 0

/-- The summand of (9.2.1). -/
noncomputable def phiTerm (b q a : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n * (n + 1) / 2) / Upstream.finiteQPoch (b * q) q n

/-- `φ(a)` of (9.2.1); `b` and `q` are explicit parameters. -/
noncomputable def phi (b q a : ℂ) : ℂ :=
  ∑' n : ℕ, phiTerm b q a n

/-- Entry 9.2.1, equation (9.2.2), verbatim. -/
def literalStatement (a b q : ℂ) : Prop :=
  phi b q a = (b + a * q) * phi b q (a * q) + 1 - b

/-! ## A ratio-test helper -/

/-- If consecutive terms satisfy `f (n+1) = f n * g n` with `g n → 0`,
then `f` is summable. -/
theorem summable_of_mul_ratio_tendsto_zero {f g : ℕ → ℂ}
    (hrec : ∀ n, f (n + 1) = f n * g n)
    (hg : Tendsto g atTop (𝓝 0)) : Summable f := by
  have hev : ∀ᶠ n in atTop, ‖g n‖ ≤ 1 / 2 := by
    have := hg.norm
    rw [norm_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hev] with n hn
  rw [hrec n, norm_mul]
  calc ‖f n‖ * ‖g n‖ ≤ ‖f n‖ * (1 / 2) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = 1 / 2 * ‖f n‖ := by ring

theorem tendsto_pow_succ_zero (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  simpa [pow_succ] using ht.mul_const q

/-- `(n+1)(n+2)/2 = n(n+1)/2 + (n+1)`. -/
theorem triangle_succ (n : ℕ) :
    (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem phiTerm_succ (b q a : ℂ) (n : ℕ) :
    phiTerm b q a (n + 1) =
      phiTerm b q a n * (a * q ^ (n + 1) / (1 - b * q * q ^ n)) := by
  rw [phiTerm, phiTerm, Upstream.finiteQPoch_succ, triangle_succ,
    div_mul_div_comm]
  ring

theorem phiTerm_summable (b q a : ℂ) (hq : printedDomain q) :
    Summable (phiTerm b q a) := by
  refine summable_of_mul_ratio_tendsto_zero (phiTerm_succ b q a) ?_
  have h1 := tendsto_pow_succ_zero q hq
  have hnum : Tendsto (fun n : ℕ => a * q ^ (n + 1)) atTop (𝓝 0) := by
    simpa using h1.const_mul a
  have hden : Tendsto (fun n : ℕ => 1 - b * q * q ^ n) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 - b * q ^ (n + 1)) atTop (𝓝 (1 - b * 0)) :=
      tendsto_const_nhds.sub (h1.const_mul b)
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using this
  first | exact hnum.div hden one_ne_zero | (have hsimpa_aux := hnum.div hden one_ne_zero; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnum.div hden one_ne_zero; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hnum.div hden one_ne_zero

/-! ## Entry 9.2.1 -/

theorem identity (a b q : ℂ) (hq : printedDomain q)
    (hden : DenominatorAdmissible b q) :
    literalStatement a b q := by
  have hF := phiTerm_summable b q a hq
  have hG := phiTerm_summable b q (a * q) hq
  -- termwise: F_n - b G_n = F_n (1 - b q^n)
  have hsplit : phi b q a - b * phi b q (a * q) =
      ∑' n : ℕ, (phiTerm b q a n - b * phiTerm b q (a * q) n) := by
    rw [phi, phi, hF.tsum_sub (hG.mul_left b), tsum_mul_left]
  have hS : Summable fun n : ℕ =>
      phiTerm b q a n - b * phiTerm b q (a * q) n :=
    hF.sub (hG.mul_left b)
  have hshift (n : ℕ) :
      phiTerm b q a (n + 1) - b * phiTerm b q (a * q) (n + 1) =
        a * q * phiTerm b q (a * q) n := by
    have hne : (1 - b * q * q ^ n) ≠ 0 := by
      intro h0
      apply hden (n + 1)
      rw [Upstream.finiteQPoch_succ, h0, mul_zero]
    have hD := hden n
    rw [phiTerm, phiTerm, phiTerm, Upstream.finiteQPoch_succ, triangle_succ]
    field_simp
    ring
  have hzero : phiTerm b q a 0 - b * phiTerm b q (a * q) 0 = 1 - b := by
    simp [phiTerm]
  have hmain : phi b q a - b * phi b q (a * q) =
      1 - b + a * q * phi b q (a * q) := by
    rw [hsplit, hS.tsum_eq_zero_add, hzero]
    congr 1
    rw [tsum_congr hshift, tsum_mul_left, phi]
  rw [literalStatement]
  linear_combination hmain

end

end RNotes.PartI.Chapter09.Entry_9_2_1


