-- Prove2me | Definitions.hex_8c.hex_16.Def_RNotes_PartI_Chapter03_Entry_3_2_4
-- name    : RNotes_PartI_Chapter03_Entry_3_2_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:41:37.390386+00:00
-- url     : https://prove2.me/theorems/8c16209c-27f5-5aa0-9489-cfc8910c448f
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_4
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_4 of the rnote repository at 10f18208.

import Definitions.hex_c2.hex_59.Def_RNotes_PartI_Chapter03_Basic
import Definitions.hex_22.hex_82.Def_RNotes_PartI_Chapter03_RRConvergentBridge
import Definitions.hex_d8.hex_23.Def_RNotes_PartI_Chapter03_CharacterLambertFive
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.4

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 87
(one-based PDF page 97); lost notebook p. 363.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.04-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.4 (p. 363). If C(q) is defined by (3.1.2), then
        5q (d/dq) C(q) = (1 − f⁵(−q⁵)/f(−q)) C(q).

with `C(q) = 1/F(q) = 1 + q/(1 + q²/(1 + ⋯))` and `f(−q) = (q;q)_∞`.

Numerical check (mpmath, 40 digits, central difference with `h = 1e-12`):
residuals 7.6e-26, 1.0e-23, 1.9e-24 at `q = 0.3, 0.2+0.35i, −0.5+0.1i`
(limited by the difference quotient).  Verdict: TRUE.

Formalisation: `C` is the limit of the continued-fraction approximants.  The
hypotheses `G(q) ≠ 0`, `H(q) ≠ 0` say that `q` is neither a zero nor a pole of
the meromorphic function `C = G/H` (Rogers), i.e. that `C(q)` is a finite
nonzero value; at the remaining points of the disc the identity is the
statement as printed.  The complex derivative is asserted to exist.

Proof strategy (Q17628):
1. C = Cproduct where Cproduct = (P₂P₃)/(P₁P₄) in terms of moving products
2. Cproduct has derivative: C'(q) = C(q) * [L₁+L₄-L₂-L₃]
3. The character identity: 5q[L₁+L₄-L₂-L₃] = 1 - fm(q)⁵/fm(q⁵)
4. Combine to get the result

The character identity is the key remaining lemma.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_4

open Filter
open RNotes.PartI.Chapter03
open RNotes.PartI.Chapter03.Entry_3_2_2
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter02.ProductDerivative

/-- The product formula for C. -/
noncomputable def Cproduct (q : ℂ) : ℂ :=
  (movingProduct 2 5 q * movingProduct 3 5 q) /
    (movingProduct 1 5 q * movingProduct 4 5 q)

/-- The actual limUnder continued fraction agrees with the product model. -/
private theorem C_eq_Cproduct (q : ℂ) (hq : ‖q‖ < 1) :
    C q = Cproduct q := by
  have h1 := movingProduct_ne_zero 1 5 (by decide) (by decide) hq
  have h2 := movingProduct_ne_zero 2 5 (by decide) (by decide) hq
  have h3 := movingProduct_ne_zero 3 5 (by decide) (by decide) hq
  have h4 := movingProduct_ne_zero 4 5 (by decide) (by decide) hq
  have h1' : poch q (q^5) ≠ 0 := by
    simpa only [movingProduct, pow_one] using h1
  have h2' : poch (q^2) (q^5) ≠ 0 := by
    simpa only [movingProduct] using h2
  have h3' : poch (q^3) (q^5) ≠ 0 := by
    simpa only [movingProduct] using h3
  have h4' : poch (q^4) (q^5) ≠ 0 := by
    simpa only [movingProduct] using h4
  rw [C_eq_G_div_H q hq,
      entry_3_2_2_G q hq, entry_3_2_2_H q hq]
  unfold Cproduct movingProduct
  simp only [pow_one]
  field_simp [h1', h2', h3', h4'] <;> ring

/-- Differentiability and the full four-residue derivative, no character axiom. -/
private theorem C_hasDerivAt (q : ℂ) (hq : ‖q‖ < 1) :
    HasDerivAt C
      (Cproduct q *
        (movingLambertSum 1 5 q + movingLambertSum 4 5 q -
         movingLambertSum 2 5 q - movingLambertSum 3 5 q)) q := by
  have hqball : q ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hq
  have hball : Metric.ball (0 : ℂ) 1 ∈ nhds q :=
    Metric.isOpen_ball.mem_nhds hqball
  have he : C =ᶠ[nhds q] Cproduct := by
    filter_upwards [hball] with z hz
    have hzball : ‖z‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    exact C_eq_Cproduct z hzball
  exact (hasDerivAt_Cproduct hq).congr_of_eventuallyEq he

/-- The character identity: 5q[L₁+L₄-L₂-L₃] = 1 - fm(q)⁵/fm(q⁵). -/
theorem character_lambert_five (q : ℂ) (hq : ‖q‖ < 1) :
    5*q*(movingLambertSum 1 5 q + movingLambertSum 4 5 q -
         movingLambertSum 2 5 q - movingLambertSum 3 5 q) =
      1 - fm q^5/fm (q^5) := by
  exact RNotes.PartI.Chapter03.CharacterLambertFive.character_lambert_five_core q hq

/-- Entry 3.2.4 conditional on the character identity. -/
private theorem entry_3_2_4_of_character
    (q : ℂ) (hq : ‖q‖ < 1)
    (hchar :
      5*q*(movingLambertSum 1 5 q + movingLambertSum 4 5 q -
           movingLambertSum 2 5 q - movingLambertSum 3 5 q) =
      1 - fm q^5/fm (q^5)) :
    ∃ c' : ℂ, HasDerivAt C c' q ∧
      5*q*c' = (1 - fm q^5/fm (q^5))*C q := by
  let D := movingLambertSum 1 5 q + movingLambertSum 4 5 q -
           movingLambertSum 2 5 q - movingLambertSum 3 5 q
  have hd : HasDerivAt C (Cproduct q*D) q := C_hasDerivAt q hq
  refine ⟨Cproduct q*D, hd, ?_⟩
  rw [C_eq_Cproduct q hq]
  calc
    5*q*(Cproduct q*D) = (5*q*D)*Cproduct q := by ring
    _ = (1-fm q^5/fm (q^5))*Cproduct q := by
      rw [show 5*q*D=1-fm q^5/fm (q^5) from hchar]

/-- Entry 3.2.4. -/
theorem entry_3_2_4 (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ c' : ℂ, HasDerivAt C c' q ∧
      5 * q * c' = (1 - fm q ^ 5 / fm (q ^ 5)) * C q :=
  entry_3_2_4_of_character q hq (character_lambert_five q hq)

end RNotes.PartI.Chapter03.Entry_3_2_4


