-- Prove2me | Definitions.hex_1e.hex_e6.Def_RNotes_PartI_Chapter03_Entry_3_2_6
-- name    : RNotes_PartI_Chapter03_Entry_3_2_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:45:23.295922+00:00
-- url     : https://prove2.me/theorems/1ee6e73b-f288-5d99-ab6b-3a823468ff56
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_6
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_6 of the rnote repository at 10f18208.

import Definitions.hex_c2.hex_59.Def_RNotes_PartI_Chapter03_Basic
import Definitions.hex_22.hex_82.Def_RNotes_PartI_Chapter03_RRConvergentBridge
import Definitions.hex_fe.hex_68.Def_RNotes_PartI_Chapter03_RRQuinticLambertBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.6

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 88
(one-based PDF page 98); lost notebook p. 364.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.06-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.6 (p. 364). If v := R(q), then
        q (1/v⁵ + v⁵) f⁵(−q⁵)/f(−q) = 1 + 6 ∑_{n=1}^∞ ( n qⁿ/(1 − qⁿ) − 5 n q^{5n}/(1 − q^{5n}) ).

Since `R(q) = q^{1/5} F(q)`, `v⁵ = q F(q)⁵` for every choice of the fifth root,
so the statement involves no branch choice.

Numerical check (mpmath, 40 digits, cf depth 400, 300-term Lambert sums):
residuals 5.5e-40, 1.3e-39, 3.6e-40 at `q = 0.3, 0.2+0.35i, −0.5+0.1i`.
Verdict: TRUE.

Formalisation: the left side is evaluated at the approximants
`v_n⁵ = q · (Fapprox q n)⁵` and asserted to converge to the right side.

Proof strategy (Q17631):
1. v5Approx_tendsto: v5Approx(q,n) → t(q) = q*F(q)^5
2. entry_3_2_6_of_scalar: conditional proof given quintic_plus_lambert
3. quintic_plus_lambert: the key scalar identity (still needs proof)
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_6

open Filter RNotes.PartI.Chapter03
open RNotes.PartI.Chapter03.RRConvergentBridge

/-- The `n`-th approximant of `v⁵ = R(q)⁵ = q F(q)⁵`. -/
noncomputable def v5Approx (q : ℂ) (n : ℕ) : ℂ :=
  q * Fapprox q n ^ 5

/-- Right side of Entry 3.2.6. -/
noncomputable def rhs (q : ℂ) : ℂ :=
  1 + 6 * ∑' n : ℕ, (((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1)) -
    5 * ((n + 1 : ℕ) : ℂ) * q ^ (5 * (n + 1)) / (1 - q ^ (5 * (n + 1))))

/-- Convergence of v5Approx to t(q) = q*F(q)^5. -/
private theorem v5Approx_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (v5Approx q) atTop (nhds (q * (F q) ^ 5)) := by
  have hF : Tendsto (Fapprox q) atTop (nhds (F q)) := by
    simpa only [← F_eq_H_div_G q hq] using
      Fapprox_tendsto_H_div_G q hq
  have hconst : Tendsto (fun _ : ℕ => q) atTop (nhds q) :=
    tendsto_const_nhds
  first | (have hsimpa_aux := hconst.mul (hF.pow 5); simp only [v5Approx] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hconst.mul (hF.pow 5); simp only [v5Approx] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hconst.mul (hF.pow 5) | (delta v5Approx; simpa only [v5Approx] using hconst.mul (hF.pow 5)) | simpa only [v5Approx] using hconst.mul (hF.pow 5)

/-- The scalar identity: q*(1/t+t)*fm(q⁵)⁵/fm(q) = rhs, where t=q*F(q)⁵. -/
theorem quintic_plus_lambert (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q * (1 / (q * (F q)^5) + q * (F q)^5) *
      fm (q^5)^5 / fm q = rhs q := by
  rw [show rhs q = 1 + 6*(lambert q - 5*lambert (q^5)) from by
    unfold rhs
    exact RRQuinticLambertBridge.rhs_series_eq q hq]
  exact RRQuinticLambertBridge.scalar_identity q hq hq0

/-- Entry 3.2.6 conditional on the scalar identity. -/
private theorem entry_3_2_6_of_scalar (q : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0)
    (hscalar :
      q * (1 / (q * (F q)^5) + q * (F q)^5) *
        fm (q^5)^5 / fm q = rhs q) :
    Tendsto
      (fun n : ℕ => q * (1 / v5Approx q n + v5Approx q n) *
        fm (q^5)^5 / fm q)
      atTop (nhds (rhs q)) := by
  have hv : Tendsto (v5Approx q) atTop
      (nhds (q * (F q)^5)) := v5Approx_tendsto q hq
  have hV0 : q * (F q)^5 ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero 5 (F_ne_zero_disk q hq))
  have hfm : fm q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hinv : Tendsto
      (fun n : ℕ => (1 : ℂ) / v5Approx q n)
      atTop (nhds ((1 : ℂ) / (q * (F q)^5))) :=
    tendsto_const_nhds.div hv hV0
  have hcq : Tendsto (fun _ : ℕ => q) atTop (nhds q) :=
    tendsto_const_nhds
  have hce5 : Tendsto
      (fun _ : ℕ => fm (q^5)^5)
      atTop (nhds (fm (q^5)^5)) := tendsto_const_nhds
  have hce : Tendsto
      (fun _ : ℕ => fm q)
      atTop (nhds (fm q)) := tendsto_const_nhds
  have ht := (((hcq.mul (hinv.add hv)).mul hce5).div hce hfm)
  change Tendsto
    (fun n : ℕ => q * (1 / v5Approx q n + v5Approx q n) *
      fm (q^5)^5 / fm q)
    atTop
    (nhds (q * (1 / (q * (F q)^5) + q * (F q)^5) *
      fm (q^5)^5 / fm q)) at ht
  rw [hscalar] at ht
  exact ht

/-- Entry 3.2.6. -/
theorem entry_3_2_6 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Tendsto (fun n => q * (1 / v5Approx q n + v5Approx q n) * fm (q ^ 5) ^ 5 / fm q)
      atTop (nhds (rhs q)) := by
  exact entry_3_2_6_of_scalar q hq hq0
    (quintic_plus_lambert q hq hq0)

end RNotes.PartI.Chapter03.Entry_3_2_6


