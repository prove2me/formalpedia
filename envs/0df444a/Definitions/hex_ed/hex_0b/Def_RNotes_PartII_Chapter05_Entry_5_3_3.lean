-- Prove2me | Definitions.hex_ed.hex_0b.Def_RNotes_PartII_Chapter05_Entry_5_3_3
-- name    : RNotes_PartII_Chapter05_Entry_5_3_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T02:09:38.975712+00:00
-- url     : https://prove2.me/theorems/ed0b8671-09cb-5075-83c1-a3c9ce195a8a
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_3
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_3 of the rnote repository at 10f18208.

import Definitions.hex_40.hex_87.Def_RNotes_PartII_Chapter05_Entry_5_3_1
import Definitions.hex_a8.hex_61.Def_RNotes_PartII_Chapter03_Entry_3_4_5

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 5.3.3

The source specializes Entry 5.3.1 at `a=-1`.  A three-way split of
`(-q;q)_infinity`, together with Jacobi's triple product and the product
forms of `phi(-q)` and `psi(q)`, gives the printed theta quotient.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_3

open RNotes

noncomputable section

/-- The disk printed for Entry 5.3.3. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the left side of Entry 5.3.3. -/
noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  (Upstream.finiteQPoch q (q ^ 2) n) ^ 2 * q ^ (2 * n ^ 2) /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n)

noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

/-- Entry 5.3.3 exactly as printed. -/
def statement (q : ℂ) : Prop :=
  sourceSeries q =
    ramanujanTheta q (q ^ 2) /
      Chapter01.Entry_1_6_6.psi q

/-- Ordinary nonvanishing of every denominator displayed by the source. -/
def DenominatorAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) ≠ 0) ∧
    Chapter01.Entry_1_6_6.psi q ≠ 0

private theorem norm_pow_lt_one (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

theorem sourceDomain_denominatorAdmissible
    (q : ℂ) (hq : sourceDomain q) : DenominatorAdmissible q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  constructor
  · exact fun n => finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (2 * n)
  · rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct q (by
        first | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux)
              | exact hq
              | (delta Chapter01.Entry_1_6_6.chapterDomain; simpa [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain] using hq)
              | (delta sourceDomain; simpa [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain] using hq)
              | (convert hq using 2 <;> first | rfl | (funext n; simp [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain]) | simp [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain])
              | simpa [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain] using hq )]
    exact mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq)

/-- The source summand is the `a=-1` specialization of Entry 5.3.1. -/
theorem sourceTerm_eq_specializedTerm (q : ℂ) (n : ℕ) :
    sourceTerm q n = Entry_5_3_1.sourceTerm (-1) q n := by
  have hfirst : -(-1 : ℂ) * q = q := by ring
  have hsecond : -q / (-1 : ℂ) = q := by ring
  rw [sourceTerm, Entry_5_3_1.sourceTerm, hfirst, hsecond]
  ring

theorem sourceSeries_eq_specializedSeries (q : ℂ) :
    sourceSeries q = Entry_5_3_1.sourceSeries (-1) q := by
  unfold sourceSeries Entry_5_3_1.sourceSeries
  exact tsum_congr (sourceTerm_eq_specializedTerm q)

theorem sourceTerm_summable (q : ℂ) (hq : sourceDomain q) :
    Summable (sourceTerm q) := by
  exact (Entry_5_3_1.sourceTerm_summable (-1) q hq).congr
    (fun n => (sourceTerm_eq_specializedTerm q n).symm)

/-- The first sentence of the source proof: Entry 5.3.1 at `a=-1`. -/
theorem specializedIdentity (q : ℂ) (hq : sourceDomain q) :
    sourceSeries q =
      ramanujanTheta (-q ^ 3) (-q ^ 3) /
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hold := Entry_5_3_1.identity (-1) q ⟨by norm_num, hq⟩
  have hfirst : (-1 : ℂ) * q ^ 3 = -q ^ 3 := by ring
  have hsecond : q ^ 3 / (-1 : ℂ) = -q ^ 3 := by ring
  rw [Entry_5_3_1.statement] at hold
  rw [sourceSeries_eq_specializedSeries, hold, hfirst, hsecond]

/-- The exact product bridge used after specializing Entry 5.3.1 at
`a=-1`. -/
theorem thetaProductBridge
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-q ^ 3) (-q ^ 3) *
        qPochhammerInfinity (-q) q =
      ramanujanTheta q (q ^ 2) := by
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one q hq 3 (by norm_num)
  have hphi := Chapter01.Entry_1_4_9.phiNeg_mul_neg_product (q ^ 3) (by
    simpa [Chapter01.Entry_1_4_9.chapterDomain] using hq3)
  have hphi' :
      ramanujanTheta (-q ^ 3) (-q ^ 3) *
          qPochhammerInfinity (-q ^ 3) (q ^ 3) =
        qPochhammerInfinity (q ^ 3) (q ^ 3) := by
    simpa [Chapter01.Entry_1_4_9.phiNeg] using hphi
  have hsplit := Chapter03.Entry_3_4_5.qPochhammerInfinity_parameter_mod_three
    (-q) q hq
  have hsplit' :
      qPochhammerInfinity (-q) q =
        qPochhammerInfinity (-q) (q ^ 3) *
          qPochhammerInfinity (-q ^ 2) (q ^ 3) *
            qPochhammerInfinity (-q ^ 3) (q ^ 3) := by
    simpa [show (-q) * q = -q ^ 2 by ring,
      show (-q) * q ^ 2 = -q ^ 3 by ring] using hsplit
  have htarget := ramanujanTheta_eq_thetaProduct
    q (q ^ 2) hq0 (pow_ne_zero 2 hq0) (by
      simpa [show q * q ^ 2 = q ^ 3 by ring] using hq3)
  rw [htarget, hsplit']
  unfold ramanujanThetaProduct
  rw [show q * q ^ 2 = q ^ 3 by ring]
  calc
    ramanujanTheta (-q ^ 3) (-q ^ 3) *
          (qPochhammerInfinity (-q) (q ^ 3) *
            qPochhammerInfinity (-q ^ 2) (q ^ 3) *
              qPochhammerInfinity (-q ^ 3) (q ^ 3)) =
        qPochhammerInfinity (-q) (q ^ 3) *
          qPochhammerInfinity (-q ^ 2) (q ^ 3) *
            (ramanujanTheta (-q ^ 3) (-q ^ 3) *
              qPochhammerInfinity (-q ^ 3) (q ^ 3)) := by ring
    _ = qPochhammerInfinity (-q) (q ^ 3) *
          qPochhammerInfinity (-q ^ 2) (q ^ 3) *
            qPochhammerInfinity (q ^ 3) (q ^ 3) := by rw [hphi']

/-- Gauss's product supplies the exact denominator bridge. -/
theorem psiProductBridge (q : ℂ) (hq : sourceDomain q) :
    Chapter01.Entry_1_6_6.psi q =
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
        qPochhammerInfinity (-q) q := by
  exact Chapter01.Entry_1_6_6.psi_eq_gaussProduct q (by
    first | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hq; simp [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hq
          | (delta Chapter01.Entry_1_6_6.chapterDomain; simpa [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain] using hq)
          | (delta sourceDomain; simpa [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain] using hq)
          | (convert hq using 2 <;> first | rfl | (funext n; simp [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain]) | simp [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain])
          | simpa [Chapter01.Entry_1_6_6.chapterDomain, sourceDomain] using hq )

/-- The identity follows from Entry 5.3.1 away from zero. -/
theorem identity_of_ne_zero
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    statement q := by
  have hold := specializedIdentity q hq
  have htheta := thetaProductBridge q hq hq0
  have hpsi := psiProductBridge q hq
  have hproduct : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  rw [statement, hold, ← htheta, hpsi]
  exact (mul_div_mul_right _ _ hproduct).symm

/-- At `q=0`, the printed series and quotient both equal one. -/
theorem identity_zero : statement 0 := by
  have hfinite : ∀ n : ℕ, RNotesQseries.qPochhammer (0 : ℂ) n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [RNotesQseries.qPochhammer_succ, ih]
        simp
  have hsource : sourceSeries 0 = 1 := by
    rw [sourceSeries, tsum_eq_single 0]
    · simp [sourceTerm, hfinite]
    · intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => simp [sourceTerm, hfinite]
  have htheta : ramanujanTheta (0 : ℂ) (0 ^ 2) = 1 := by
    simpa using ramanujanTheta_right_zero (0 : ℂ)
  have hpsi : Chapter01.Entry_1_6_6.psi (0 : ℂ) = 1 := by
    have h := psiProductBridge 0 (by norm_num [sourceDomain])
    simpa [qPochhammerInfinity, qPochhammerFactor] using h
  rw [statement, hsource, htheta, hpsi, div_one]

/-- Faithful formalization of Part II, Entry 5.3.3. -/
theorem identity (q : ℂ) (hq : sourceDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero
  · exact identity_of_ne_zero q hq hq0

end

end RNotes.PartII.Chapter05.Entry_5_3_3


