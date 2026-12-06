-- Prove2me | Definitions.hex_65.hex_cb.Def_RNotes_PartI_Chapter05_OddPart
-- name    : RNotes_PartI_Chapter05_OddPart
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:42:00.618407+00:00
-- url     : https://prove2.me/theorems/65cb4f37-e264-5818-b011-74a7f59d0371
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.OddPart
-- statement:
--   Support module `RNotes.PartI.Chapter05.OddPart` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.OddPart of the rnote repository at 70aab5fc.

import Definitions.hex_0e.hex_55.Def_RNotes_PartI_Chapter05_ContinuedFractionDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 5: odd part of a continued fraction (special case of Theorem 5.5.1)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, Theorem 5.5.1,
printed page 141 (one-based PDF page 149).

We prove the contraction identity in the case used by Entries 5.5.1–5.5.4: the
"long" fraction `K(b_n/d_n)` has `b_1 = 1` and all odd-index partial
denominators `d_{2k+1} = 1`; the "short" fraction `1 + K(β_n/δ_n)` has
`δ_1 = d_2 + b_2 + b_3`, `β_1 = -b_2`, and for `k ≥ 1`
`δ_{k+1} = d_{2k+2} + b_{2k+2} + b_{2k+3}`, `β_{k+1} = -b_{2k+1} b_{2k+2}`.
Then the canonical numerators/denominators satisfy
`P^{long}_{2k+1} = Q^{short}_k + P^{short}_k` and `Q^{long}_{2k+1} = Q^{short}_k`,
i.e. the `(2k+1)`th approximant of the long fraction is the `k`th approximant
of the short one.
-/

namespace RNotes.PartI.Chapter05.OddPart

open RNotes.PartI.Chapter05.ContinuedFractionDefs

variable {K : Type*} [CommRing K]

/-- Two-step recurrence for the odd-index terms of any sequence satisfying the
three-term recurrence `X_{n+2} = d_{n+2} X_{n+1} + b_{n+2} X_n`. -/
lemma odd_rec (b d X : ℕ → K) (hd : ∀ k, d (2 * k + 1) = 1)
    (hX : ∀ n, X (n + 2) = d (n + 2) * X (n + 1) + b (n + 2) * X n) (k : ℕ) :
    X (2 * k + 5) = (d (2 * k + 4) + b (2 * k + 4) + b (2 * k + 5)) * X (2 * k + 3)
        - b (2 * k + 3) * b (2 * k + 4) * X (2 * k + 1) := by
  have h5 := hX (2 * k + 3)
  have h4 := hX (2 * k + 2)
  have h3 := hX (2 * k + 1)
  have d5 : d (2 * k + 3 + 2) = 1 := by
    have := hd (k + 2); rw [show 2 * (k + 2) + 1 = 2 * k + 3 + 2 by ring] at this; exact this
  have d3 : d (2 * k + 1 + 2) = 1 := by
    have := hd (k + 1); rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring] at this; exact this
  rw [d5] at h5
  rw [d3] at h3
  simp only [show 2 * k + 3 + 2 = 2 * k + 5 by ring, show 2 * k + 3 + 1 = 2 * k + 4 by ring,
    show 2 * k + 2 + 1 = 2 * k + 3 by ring, show 2 * k + 1 + 1 = 2 * k + 2 by ring] at h5 h4 h3
  linear_combination h5 + h4 - b (2 * k + 4) * h3

/-- Odd-part contraction (special case of Theorem 5.5.1). -/
theorem odd_part (b d β δ : ℕ → K) (hb1 : b 1 = 1) (hd : ∀ k, d (2 * k + 1) = 1)
    (hδ1 : δ 1 = d 2 + b 2 + b 3) (hβ1 : β 1 = -b 2)
    (hδ : ∀ k, δ (k + 2) = d (2 * k + 4) + b (2 * k + 4) + b (2 * k + 5))
    (hβ : ∀ k, β (k + 2) = -(b (2 * k + 3) * b (2 * k + 4))) (k : ℕ) :
    cfP b d (2 * k + 1) = cfQ β δ k + cfP β δ k ∧ cfQ b d (2 * k + 1) = cfQ β δ k := by
  have hd1 : d 1 = 1 := hd 0
  have hd3 : d 3 = 1 := hd 1
  have key : ∀ k, (cfP b d (2 * k + 1) = cfQ β δ k + cfP β δ k ∧
      cfQ b d (2 * k + 1) = cfQ β δ k) ∧
      (cfP b d (2 * (k + 1) + 1) = cfQ β δ (k + 1) + cfP β δ (k + 1) ∧
      cfQ b d (2 * (k + 1) + 1) = cfQ β δ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨by simp [hb1], by simp [hd1]⟩, ?_⟩
      have p3 := cfP_succ_succ b d 1
      have p2 := cfP_succ_succ b d 0
      have q3 := cfQ_succ_succ b d 1
      have q2 := cfQ_succ_succ b d 0
      simp only [cfP_zero, cfQ_zero] at p2 q2
      simp only [cfP_one, cfQ_one] at p3 q3
      norm_num at p3 p2 q3 q2 ⊢
      rw [p3, p2, q3, q2, hδ1, hβ1, hd1, hd3, hb1]
      constructor <;> ring
    | succ k ih =>
      obtain ⟨⟨hP0, hQ0⟩, ⟨hP1, hQ1⟩⟩ := ih
      refine ⟨⟨hP1, hQ1⟩, ?_⟩
      have rP := odd_rec b d (cfP b d) hd (cfP_succ_succ b d) k
      have rQ := odd_rec b d (cfQ b d) hd (cfQ_succ_succ b d) k
      have sP := cfP_succ_succ β δ k
      have sQ := cfQ_succ_succ β δ k
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at hP1 hQ1
      rw [show 2 * (k + 1 + 1) + 1 = 2 * k + 5 by ring, show k + 1 + 1 = k + 2 by ring, rP, rQ,
        sP, sQ, hδ, hβ, hP1, hQ1, hP0, hQ0]
      constructor <;> ring
  exact (key k).1

/-- Value form: when the short denominator is nonzero, the `k`th approximant of
`1 + K(β_n/δ_n)` equals the `(2k+1)`th approximant of `K(b_n/d_n)`. -/
theorem value_eq {F : Type*} [Field F] (Pl Ql Ps Qs : F) (hP : Pl = Qs + Ps) (hQ : Ql = Qs)
    (h : Qs ≠ 0) : 1 + Ps / Qs = Pl / Ql := by
  rw [hP, hQ]; field_simp

end RNotes.PartI.Chapter05.OddPart


