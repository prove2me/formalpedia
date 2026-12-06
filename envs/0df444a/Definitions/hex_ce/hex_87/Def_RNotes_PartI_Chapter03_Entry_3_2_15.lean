-- Prove2me | Definitions.hex_ce.hex_87.Def_RNotes_PartI_Chapter03_Entry_3_2_15
-- name    : RNotes_PartI_Chapter03_Entry_3_2_15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:02:54.592197+00:00
-- url     : https://prove2.me/theorems/ce870221-be81-542c-bd06-7ba54b6196a9
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_15
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_15` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_15 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_d0.hex_74.Def_RNotes_PartI_Chapter02_RRQuinticProduct
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_4d.hex_bb.Def_RNotes_PartI_Chapter02_T2Analytic
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.15

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 94
(one-based PDF page 104); lost notebook p. 347.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.15-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.15 (p. 347). If
        2u := 11 + (q;q)⁶_∞ / (q (q⁵;q⁵)⁶_∞)
    and
        2v := 11 + (q^{1/5};q^{1/5})_∞ / (q^{1/5} (q⁵;q⁵)_∞),
    then
        ⁵√(√(u² + 1) − u) = √(v² + 1) − v
          = q^{1/5} (q;q⁵)_∞ (q⁴;q⁵)_∞ / ((q²;q⁵)_∞ (q³;q⁵)_∞).

Domain: real `0 < q < 1`, positive roots (the book gives no domain).

## Numerical check: the printed statement is FALSE (the `v` part)

mpmath, 40 digits, 800-factor products, at `q = 0.3, 0.07, 0.6`:
* `⁵√(√(u²+1) − u) − RHS`: 1.1e-41, −8.0e-41, 3.4e-41 (TRUE);
* `√(v²+1) − v − RHS` with the printed `2v = 11 + ⋯`: −0.526, −0.461, −0.528 (FALSE);
* with `2v = 1 + ⋯` instead: 1.1e-41, 1.1e-41, 3.4e-41 (TRUE).

The printed `11` in the definition of `2v` is evidently a misprint for `1`
(compare Entry 3.2.7, p. 89, which is the same statement with `2v = 1 + ⋯`,
and the book says Entry 3.2.15 is Entry 11(iii) of Chapter 19, as is 3.2.7).
Master should check.  The printed statement is kept verbatim as
`literalStatement`; the true `u` half and the corrected `v` half are stated
separately.
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_15

open RNotes.PartI.Chapter02

/-- `u`: `2u = 11 + (q;q)⁶_∞/(q (q⁵;q⁵)⁶_∞)`. -/
noncomputable def u (q : ℝ) : ℝ :=
  (11 + qPochR q q ^ 6 / (q * qPochR (q ^ 5) (q ^ 5) ^ 6)) / 2

/-- The printed `v`: `2v = 11 + (q^{1/5};q^{1/5})_∞/(q^{1/5} (q⁵;q⁵)_∞)`. -/
noncomputable def vPrinted (q : ℝ) : ℝ :=
  (11 + qPochR (q ^ ((1 : ℝ) / 5)) (q ^ ((1 : ℝ) / 5)) /
    (q ^ ((1 : ℝ) / 5) * qPochR (q ^ 5) (q ^ 5))) / 2

/-- The corrected `v`: `2v = 1 + (q^{1/5};q^{1/5})_∞/(q^{1/5} (q⁵;q⁵)_∞)`. -/
noncomputable def vCorrected (q : ℝ) : ℝ :=
  (1 + qPochR (q ^ ((1 : ℝ) / 5)) (q ^ ((1 : ℝ) / 5)) /
    (q ^ ((1 : ℝ) / 5) * qPochR (q ^ 5) (q ^ 5))) / 2

/-- The right-hand product `q^{1/5}(q;q⁵)_∞(q⁴;q⁵)_∞/((q²;q⁵)_∞(q³;q⁵)_∞)`. -/
noncomputable def rhs (q : ℝ) : ℝ :=
  q ^ ((1 : ℝ) / 5) * qPochR q (q ^ 5) * qPochR (q ^ 4) (q ^ 5) /
    (qPochR (q ^ 2) (q ^ 5) * qPochR (q ^ 3) (q ^ 5))

/-! ## Product transport, independent of continued-fraction convergence -/

private noncomputable abbrev E315 (x : ℝ) : ℝ :=
  qPochR x x

private noncomputable def unit315 (q : ℝ) : ℝ :=
  qPochR q (q^5) * qPochR (q^4) (q^5) /
    (qPochR (q^2) (q^5) * qPochR (q^3) (q^5))

private theorem E315_pos (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    0 < E315 x :=
  qPochR_pos _ _
    (by simpa [abs_of_pos h0] using h1)
    (by simpa [abs_of_pos h0] using h1)

private theorem abs_pow_lt315 (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : |q^n| < 1 := by
  rw [abs_of_pos (pow_pos h0 _)]
  exact pow_lt_one₀ h0.le h1 hn

private theorem unit315_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < unit315 q := by
  have h5 := abs_pow_lt315 q h0 h1 5 (by decide)
  unfold unit315
  exact div_pos
    (mul_pos
      (qPochR_pos _ _ (by simpa [abs_of_pos h0] using h1) h5)
      (qPochR_pos _ _ (abs_pow_lt315 q h0 h1 4 (by decide)) h5))
    (mul_pos
      (qPochR_pos _ _ (abs_pow_lt315 q h0 h1 2 (by decide)) h5)
      (qPochR_pos _ _ (abs_pow_lt315 q h0 h1 3 (by decide)) h5))

private theorem rhs_eq_mul315 (q : ℝ) :
    rhs q = q^((1 : ℝ)/5) * unit315 q := by
  unfold rhs unit315
  ring

private theorem rhs_pos315 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < rhs q := by
  rw [rhs_eq_mul315]
  exact mul_pos (Real.rpow_pos_of_pos h0 _) (unit315_pos q h0 h1)

private theorem fifth_root315 (q : ℝ) (hq : 0 < q) :
    (q^((1 : ℝ)/5))^5 = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  norm_num

private theorem poch_cast315 (a b : ℝ) (hb : |b| < 1) :
    (qPochR a b : ℂ) =
      RNotes.qPochhammerInfinity (a : ℂ) (b : ℂ) := by
  have h : HasProd (fun n : ℕ => 1-a*b^n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  have hc := h.map Complex.ofRealHom Complex.continuous_ofReal
  have hc' : HasProd (RNotes.qPochhammerFactor (a:ℂ) (b:ℂ))
      (qPochR a b : ℂ) := by
    first | (have hsimpa_aux := hc; simp [Function.comp_def, RNotes.qPochhammerFactor] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hc; simp [Function.comp_def, RNotes.qPochhammerFactor] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hc
          | (delta Function.comp_def; simpa [Function.comp_def, RNotes.qPochhammerFactor] using hc)
          | (delta RNotes.qPochhammerFactor; simpa [Function.comp_def, RNotes.qPochhammerFactor] using hc)
          | (convert hc using 2 <;> first | rfl | (funext n; simp [Function.comp_def, RNotes.qPochhammerFactor]) | simp [Function.comp_def, RNotes.qPochhammerFactor])
          | simpa [Function.comp_def, RNotes.qPochhammerFactor] using hc
  exact hc'.tprod_eq.symm

private theorem E_cast315 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (E315 x : ℂ) = RNotes.eulerFunction (x : ℂ) :=
  poch_cast315 _ _ (by simpa [abs_of_pos h0] using h1)

private theorem unit_cast315 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (unit315 q : ℂ) =
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.U (q : ℂ) := by
  have h5 := abs_pow_lt315 q h0 h1 5 (by decide)
  unfold unit315 RNotes.PartI.Chapter01.Entry_1_3_1_Products.U
    RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct
  simp only [Complex.ofReal_div, Complex.ofReal_mul, pow_one]
  rw [poch_cast315 _ _ h5, poch_cast315 _ _ h5,
    poch_cast315 _ _ h5, poch_cast315 _ _ h5]
  push_cast <;> rfl

/-! ## The two inverse equations for the actual RHS product -/

private theorem u_inverse315 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    2*u q = 1/(rhs q)^5 - (rhs q)^5 := by
  let r : ℝ := q^((1 : ℝ)/5)
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hr1 : r < 1 := Real.rpow_lt_one h0.le h1 (by norm_num)
  have hr5 : r^5 = q := fifth_root315 q h0
  have hr25 : r^25 = q^5 := by rw [← hr5]; ring
  have hn : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hnr : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have h5 : (r : ℂ)^5 = (q : ℂ) := by exact_mod_cast hr5
  have h25 : (r : ℂ)^25 = ((q^5 : ℝ) : ℂ) := by
    exact_mod_cast hr25
  have hq50 : 0 < q^5 := pow_pos h0 5
  have hq51 : q^5 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hc :=
    RRQuinticProduct.rr_quintic_product_mul_pow (r : ℂ) hn hnr
  rw [h5, h25, ← unit_cast315 q h0 h1,
    ← E_cast315 q h0 h1, ← E_cast315 (q^5) hq50 hq51] at hc
  have he : 1/(r*unit315 q)^5 - (r*unit315 q)^5 =
      11 + E315 q^6/(q*E315 (q^5)^6) := by
    exact_mod_cast hc
  have hR : rhs q = r*unit315 q := rhs_eq_mul315 q
  rw [hR, he]
  unfold u
  change 2*((11+E315 q^6/(q*E315 (q^5)^6))/2) = _
  ring

private theorem v_inverse315 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    2*vCorrected q = 1/rhs q - rhs q := by
  let r : ℝ := q^((1 : ℝ)/5)
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hr1 : r < 1 := Real.rpow_lt_one h0.le h1 (by norm_num)
  have hr5 : r^5 = q := fifth_root315 q h0
  have hr25 : r^25 = q^5 := by rw [← hr5]; ring
  have hn : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have h5 : (r : ℂ)^5 = (q : ℂ) := by exact_mod_cast hr5
  have h25 : (r : ℂ)^25 = ((q^5 : ℝ) : ℂ) := by
    exact_mod_cast hr25
  have hq50 : 0 < q^5 := pow_pos h0 5
  have hq51 : q^5 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hc :=
    RNotes.PartI.Chapter01.Entry_1_3_1_Products.reciprocal_identity
      (r : ℂ) hn
  rw [h5, h25, ← unit_cast315 q h0 h1,
    ← E_cast315 r hr0 hr1, ← E_cast315 (q^5) hq50 hq51] at hc
  have he : E315 r =
      E315 (q^5)*(1/unit315 q-r-r^2*unit315 q) := by
    exact_mod_cast hc
  have hE : E315 (q^5) ≠ 0 := (E315_pos _ hq50 hq51).ne'
  have hU : unit315 q ≠ 0 := (unit315_pos q h0 h1).ne'
  have hR : rhs q = r*unit315 q := rhs_eq_mul315 q
  rw [hR]
  change 2*((1+E315 r/(r*E315 (q^5)))/2) =
    1/(r*unit315 q)-r*unit315 q
  rw [he]
  field_simp [hr0.ne', hE, hU] <;> ring

/-! ## Pure algebra and the three requested theorems -/

private theorem radical_inverse315 {a x : ℝ} (hx : 0 < x)
    (h : 2*a = 1/x-x) : Real.sqrt (a^2+1)-a = x := by
  have he : 2*a+x = 1/x := by linarith only [h]
  have hm : (2*a+x)*x = 1 := (eq_div_iff hx.ne').mp he
  have hp : x^2+2*a*x = 1 := by nlinarith only [hm]
  have hpos : 0 < a+x := by
    by_contra! hn
    have hn' : 2*a+x ≤ 0 := by linarith only [hn, hx]
    have hh := mul_nonpos_of_nonneg_of_nonpos hx.le hn'
    nlinarith only [hh, hp]
  have hs : (a+x)^2 = a^2+1 := by nlinarith only [hp]
  rw [← hs, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
  ring

/-- The printed Entry 3.2.15, verbatim. -/
def literalStatement : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 →
    (Real.sqrt (u q ^ 2 + 1) - u q) ^ ((1 : ℝ) / 5) = Real.sqrt (vPrinted q ^ 2 + 1) - vPrinted q ∧
      Real.sqrt (vPrinted q ^ 2 + 1) - vPrinted q = rhs q

/-- The `u` half of Entry 3.2.15 (numerically TRUE as printed). -/
theorem entry_3_2_15_u (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.sqrt (u q ^ 2 + 1) - u q) ^ ((1 : ℝ) / 5) = rhs q := by
  have hx := rhs_pos315 q hq0 hq1
  have h := radical_inverse315 (pow_pos hx 5)
    (u_inverse315 q hq0 hq1)
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

/-- The corrected `v` half, with the printed 11 replaced by 1. -/
theorem entry_3_2_15_v_corrected (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Real.sqrt (vCorrected q ^ 2 + 1) - vCorrected q = rhs q :=
  radical_inverse315 (rhs_pos315 q hq0 hq1)
    (v_inverse315 q hq0 hq1)

/-- Stronger than the negation of the universal literal statement:
    the printed `v` half fails at every admissible nome. -/
theorem vPrinted_ne_rhs (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Real.sqrt (vPrinted q ^ 2 + 1) - vPrinted q ≠ rhs q := by
  intro hbad
  have hx := rhs_pos315 q hq0 hq1
  have hv := v_inverse315 q hq0 hq1
  have he : 2*vCorrected q+rhs q = 1/rhs q := by
    linarith only [hv]
  have hm : (2*vCorrected q+rhs q)*rhs q = 1 :=
    (eq_div_iff hx.ne').mp he
  have hd : vPrinted q = vCorrected q+5 := by
    unfold vPrinted vCorrected
    ring
  have hs := Real.sq_sqrt
    (show 0 ≤ vPrinted q^2+1 by positivity)
  have hr : Real.sqrt (vPrinted q^2+1) = vPrinted q+rhs q := by
    linarith only [hbad]
  rw [hr, hd] at hs
  have hz : 10*rhs q = 0 := by
    nlinarith only [hs, hm]
  linarith only [hz, hx]

/-- The printed statement is false (numerically, at `q = 0.3` the `v` side
misses the product by `0.526`). -/
theorem not_literalStatement : ¬ literalStatement := by
  intro h
  exact vPrinted_ne_rhs (3/10 : ℝ) (by norm_num) (by norm_num)
    (h (3/10 : ℝ) (by norm_num) (by norm_num)).2

end RNotes.PartI.Chapter03.Entry_3_2_15


