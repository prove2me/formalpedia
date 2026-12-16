-- Prove2me | Definitions.hex_d8.hex_f6.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Proof
-- name    : RNotes_PartII_Chapter06_Entry_6_5_3_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:22:58.695479+00:00
-- url     : https://prove2.me/theorems/d8f6b4d6-c71c-5ce1-ac97-4bb9609f3263
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_3_Proof
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_3_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_3_Proof of the rnote repository at ff7e780a.

import Definitions.hex_16.hex_25.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Fubini

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 6.5.3: product-tail continuation and ordinary quotient recovery

Andrews--Berndt Part II, printed pp.140--141 / PDF148--149. The phrase
"any complex number a" omits the ordinary denominator locus. The corrected
statement uses the actual complementary product tails, including every
exceptional parameter. Its equivalence with the printed quotients is proved
by exact finite-prefix splitting on the ordinary locus.
-/
namespace RNotes.PartII.Chapter06.Entry_6_5_3_Proof
open RNotes Filter Entry_6_5_3_Expansion
open scoped BigOperators Topology

/-- The source's parameter-dependent infinite denominator. -/
noncomputable def clearingProduct (a q : ℂ) := qPochhammerInfinity (a*q) (q^2)

/-- The actual convergent product-tail continuation, preserving the final source series. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  (∑' n, continuedLeftTerm a q n) = 2*(∑' n, continuedRightTerm a q n) -
    qPochhammerInfinity q (q^2)*Entry_6_5_3.secondRightSeries a q

/-- The printed disk condition permits a zero first parameter denominator. -/
theorem printedDomain_allows_denominator_zero :
    Entry_6_5_3.printedDomain 4 (1/4:ℂ) ∧ ¬Entry_6_5_3.LiteralAdmissible 4 (1/4:ℂ) := by
  constructor
  · norm_num [Entry_6_5_3.printedDomain,Entry_6_5_3.chapterDomain,Complex.norm_real]
  · intro h
    have hz := h.2.1 1
    norm_num [Upstream.finiteQPoch,RNotesQseries.qPoch] at hz

/-- The zero-base continued left row is supported at its zeroth index. -/
theorem continuedLeftTerm_zero (a : ℂ) (n : ℕ) :
    continuedLeftTerm a 0 n = if n=0 then 1 else 0 := by
  by_cases hn : n=0
  · subst n
    simp [continuedLeftTerm,tail,qPochhammerInfinity,qPochhammerFactor,Upstream.finiteQPoch]
  · simp [continuedLeftTerm,zero_pow hn,hn]

/-- The zero-base continued right row is likewise supported at zero. -/
theorem continuedRightTerm_zero (a : ℂ) (n : ℕ) :
    continuedRightTerm a 0 n = if n=0 then 1 else 0 := by
  by_cases hn : n=0
  · subst n
    simp [continuedRightTerm,tail,qPochhammerInfinity,qPochhammerFactor]
  · have he : 2*n^2 ≠ 0 := Nat.mul_ne_zero (by decide) (pow_ne_zero _ hn)
    simp [continuedRightTerm,zero_pow he,hn]

/-- The expanded double series proves absolute convergence; the zero base is finite support. -/
theorem continuedLeftTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (continuedLeftTerm a q) := by
  by_cases hq0 : q=0
  · subst q
    exact ((hasSum_ite_eq 0 (1:ℂ)).summable).congr (fun n => (continuedLeftTerm_zero a n).symm)
  · exact (leftDoubleTerm_summable a q hq).prod.congr (leftDouble_row a q hq hq0)

/-- The right Euler double series converges for arbitrary parameter size. -/
theorem continuedRightTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (continuedRightTerm a q) := by
  by_cases hq0 : q=0
  · subst q
    exact ((hasSum_ite_eq 0 (1:ℂ)).summable).congr (fun n => (continuedRightTerm_zero a n).symm)
  · exact (rightDoubleTerm_summable a q hq).prod.congr (rightDouble_row a q hq hq0)

/-- Splitting after n odd factors gives the actual source clearing identity. -/
theorem clearingProduct_split (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    clearingProduct a q = Upstream.finiteQPoch (a*q) (q^2) n*tail a q n := by
  have h := qPochhammerInfinity_eq_finite_mul_shift (a*q) (q^2)
    (Chapter01.Heine.norm_sq_lt_one q hq) n
  have he : (a*q)*(q^2)^n=a*q^(2*n+1) := by rw [← pow_mul,pow_add,pow_one]; ring
  simpa only [clearingProduct,tail,he] using h

/-- Termwise source clearing uses only the source's finite nonvanishing conditions. -/
theorem clearingProduct_mul_leftTerm (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_5_3.LiteralAdmissible a q) (n : ℕ) :
    clearingProduct a q*Entry_6_5_3.leftTerm a q n=continuedLeftTerm a q n := by
  rw [clearingProduct_split a q hq n]
  unfold Entry_6_5_3.leftTerm continuedLeftTerm
  field_simp [hreg.1 n,hreg.2.1 n]

/-- The same finite-prefix split clears the first right-hand row. -/
theorem clearingProduct_mul_firstRightTerm (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_5_3.LiteralAdmissible a q) (n : ℕ) :
    clearingProduct a q*Entry_6_5_3.firstRightTerm a q n=continuedRightTerm a q n := by
  rw [clearingProduct_split a q hq n]
  unfold Entry_6_5_3.firstRightTerm continuedRightTerm
  field_simp [hreg.2.1 n]

/-- Convergence of the literal left row follows by multiplication by a nonzero constant. -/
theorem leftTerm_summable (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_5_3.LiteralAdmissible a q) : Summable (Entry_6_5_3.leftTerm a q) := by
  apply ((continuedLeftTerm_summable a q hq).mul_left (clearingProduct a q)⁻¹).congr
  intro n
  rw [← clearingProduct_mul_leftTerm a q hq hreg,← mul_assoc,
    inv_mul_cancel₀ (show clearingProduct a q ≠ 0 from hreg.2.2),one_mul]

/-- Convergence of the literal first right row is recovered on the same locus. -/
theorem firstRightTerm_summable (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_5_3.LiteralAdmissible a q) : Summable (Entry_6_5_3.firstRightTerm a q) := by
  apply ((continuedRightTerm_summable a q hq).mul_left (clearingProduct a q)⁻¹).congr
  intro n
  rw [← clearingProduct_mul_firstRightTerm a q hq hreg,← mul_assoc,
    inv_mul_cancel₀ (show clearingProduct a q ≠ 0 from hreg.2.2),one_mul]

/-- The actual series are related by summing finite-prefix clearing identities. -/
theorem clearingProduct_mul_leftSeries (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_5_3.LiteralAdmissible a q) :
    clearingProduct a q*Entry_6_5_3.leftSeries a q=∑' n,continuedLeftTerm a q n := by
  rw [Entry_6_5_3.leftSeries,← tsum_mul_left]
  exact tsum_congr (clearingProduct_mul_leftTerm a q hq hreg)

/-- The right series obeys the same scalar clearing identity. -/
theorem clearingProduct_mul_firstRightSeries (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_5_3.LiteralAdmissible a q) :
    clearingProduct a q*Entry_6_5_3.firstRightSeries a q=∑' n,continuedRightTerm a q n := by
  rw [Entry_6_5_3.firstRightSeries,← tsum_mul_left]
  exact tsum_congr (clearingProduct_mul_firstRightTerm a q hq hreg)

/-- Equivalence with the source quotient cancels the clearing product only on its ordinary locus. -/
theorem relationToSource (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_5_3.LiteralAdmissible a q) :
    correctedStatement a q ↔ Entry_6_5_3.literalStatement a q := by
  have hD : clearingProduct a q ≠ 0 := hreg.2.2
  unfold correctedStatement Entry_6_5_3.literalStatement Entry_6_5_3.rightProductRatio
  rw [← clearingProduct_mul_leftSeries a q hq hreg,← clearingProduct_mul_firstRightSeries a q hq hreg]
  change clearingProduct a q*Entry_6_5_3.leftSeries a q =
      2*(clearingProduct a q*Entry_6_5_3.firstRightSeries a q)-
        qPochhammerInfinity q (q^2)*Entry_6_5_3.secondRightSeries a q ↔
    Entry_6_5_3.leftSeries a q=2*Entry_6_5_3.firstRightSeries a q-
      (qPochhammerInfinity q (q^2)/clearingProduct a q)*Entry_6_5_3.secondRightSeries a q
  constructor <;> intro h <;> field_simp [hD] at * <;> linear_combination h

/-- At zero base the source continuation is exactly `1=2-1`. -/
theorem correctedIdentity_zero (a : ℂ) : correctedStatement a 0 := by
  have hs : Entry_6_5_3.secondRightSeries a 0=1 := by
    unfold Entry_6_5_3.secondRightSeries
    rw [tsum_eq_single 0]
    · simp [Entry_6_5_3.secondRightTerm,Upstream.finiteQPoch]
    · intro n hn
      simp [Entry_6_5_3.secondRightTerm,zero_pow (pow_ne_zero 2 hn)]
  unfold correctedStatement
  simp_rw [continuedLeftTerm_zero,continuedRightTerm_zero]
  rw [hs]
  norm_num [qPochhammerInfinity,qPochhammerFactor]

/-- The Euler/Fubini producer proves the continuation for every complex parameter.
The zero base is supplied by direct evaluation, so no punctured-disk restriction remains. -/
theorem correctedIdentity (a q : ℂ) (hdom : Entry_6_5_3.printedDomain a q) :
    correctedStatement a q := by
  by_cases hq0 : q=0
  · subst q
    exact correctedIdentity_zero a
  · exact Entry_6_5_3_Fubini.correctedIdentity_of_ne_zero a q hdom hq0

/-- The ordinary source identity follows on precisely its denominator locus.
All three printed series have independently established absolute convergence. -/
theorem entry (a q : ℂ) (hdom : Entry_6_5_3.printedDomain a q)
    (hreg : Entry_6_5_3.LiteralAdmissible a q) : Entry_6_5_3.literalStatement a q :=
  (relationToSource a q hdom hreg).mp (correctedIdentity a q hdom)

end RNotes.PartII.Chapter06.Entry_6_5_3_Proof


