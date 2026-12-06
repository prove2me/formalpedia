-- Prove2me | Definitions.hex_0e.hex_55.Def_RNotes_PartI_Chapter05_ContinuedFractionDefs
-- name    : RNotes_PartI_Chapter05_ContinuedFractionDefs
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:36:22.58313+00:00
-- url     : https://prove2.me/theorems/0e553311-c206-5f8f-a017-896648312120
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ContinuedFractionDefs
-- statement:
--   Support module `RNotes.PartI.Chapter05.ContinuedFractionDefs` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ContinuedFractionDefs of the rnote repository at 163a232e.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 5: canonical numerators and denominators of continued fractions

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, Section 5.1,
printed page 125 (one-based PDF page 133), equations (5.1.1)–(5.1.3), and
Theorem 5.5.1 (printed page 141, PDF page 149) for general partial denominators.

For `b_0 + b_1/(d_1 + b_2/(d_2 + ⋯))` the canonical numerators and denominators
satisfy `P_{-1} = 1, Q_{-1} = 0, P_0 = 0, Q_0 = 1`,
`P_n = d_n P_{n-1} + b_n P_{n-2}`, `Q_n = d_n Q_{n-1} + b_n Q_{n-2}`, and the
`n`th approximant is `b_0 + P_n / Q_n`.  (With `d_n = 1` and `b_0 = 0` this is
exactly (5.1.2)–(5.1.3).)

Indexing: `gpq b d k` is the pair `(P_{k-1}, Q_{k-1})`; the sequences `b d` are
read at indices `n ≥ 1` (index `0` unused).
-/

namespace RNotes.PartI.Chapter05.ContinuedFractionDefs

variable {K : Type*} [CommRing K]

/-- `gpq b d k = (P_{k-1}, Q_{k-1})` for `b_0 + K(b_n / d_n)`. -/
def gpq (b d : ℕ → K) : ℕ → K × K
  | 0 => (1, 0)
  | 1 => (0, 1)
  | k + 2 => d (k + 1) • gpq b d (k + 1) + b (k + 1) • gpq b d k

/-- Canonical numerator `P_n` of `K(b_n/d_n)`. -/
def cfP (b d : ℕ → K) (n : ℕ) : K := (gpq b d (n + 1)).1

/-- Canonical denominator `Q_n` of `K(b_n/d_n)`. -/
def cfQ (b d : ℕ → K) (n : ℕ) : K := (gpq b d (n + 1)).2

/-- Canonical numerator `P_n` of `K(a_n/1)` as in (5.1.2)–(5.1.3). -/
def P (a : ℕ → K) (n : ℕ) : K := cfP a (fun _ => 1) n

/-- Canonical denominator `Q_n` of `K(a_n/1)` as in (5.1.2)–(5.1.3). -/
def Q (a : ℕ → K) (n : ℕ) : K := cfQ a (fun _ => 1) n

@[simp] lemma cfP_zero (b d : ℕ → K) : cfP b d 0 = 0 := rfl
@[simp] lemma cfQ_zero (b d : ℕ → K) : cfQ b d 0 = 1 := rfl
@[simp] lemma cfP_one (b d : ℕ → K) : cfP b d 1 = b 1 := by simp [cfP, gpq]
@[simp] lemma cfQ_one (b d : ℕ → K) : cfQ b d 1 = d 1 := by simp [cfQ, gpq]

lemma cfP_succ_succ (b d : ℕ → K) (n : ℕ) :
    cfP b d (n + 2) = d (n + 2) * cfP b d (n + 1) + b (n + 2) * cfP b d n := by
  show (d (n + 2) • gpq b d (n + 2) + b (n + 2) • gpq b d (n + 1)).1 = _
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  rfl

lemma cfQ_succ_succ (b d : ℕ → K) (n : ℕ) :
    cfQ b d (n + 2) = d (n + 2) * cfQ b d (n + 1) + b (n + 2) * cfQ b d n := by
  show (d (n + 2) • gpq b d (n + 2) + b (n + 2) • gpq b d (n + 1)).2 = _
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rfl

end RNotes.PartI.Chapter05.ContinuedFractionDefs


