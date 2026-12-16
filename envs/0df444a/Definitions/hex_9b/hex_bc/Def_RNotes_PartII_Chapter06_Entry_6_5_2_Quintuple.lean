-- Prove2me | Definitions.hex_9b.hex_bc.Def_RNotes_PartII_Chapter06_Entry_6_5_2_Quintuple
-- name    : RNotes_PartII_Chapter06_Entry_6_5_2_Quintuple
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:06:25.667207+00:00
-- url     : https://prove2.me/theorems/9bbc4840-762b-5ce1-b117-e171d1412373
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_2_Quintuple
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_2_Quintuple` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_2_Quintuple of the rnote repository at ff7e780a.

import Definitions.hex_df.hex_d2.Def_RNotes_PartII_Chapter06_Entry_6_5_2_Proof
import Definitions.hex_d7.hex_a7.Def_RNotes_PartII_Chapter06_Entry_6_5_2_QuintupleProducts

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 6.5.2: the two quintuple-product numerator bridges

Andrews--Berndt Part II, printed pp.137--139 / PDF145--147, formulas
(6.5.7)--(6.5.10). The already proved theta quotients are converted into
the literal bilateral numerators by Chan's quintuple identity with
`Q=q^8,z=q⁻¹` and `Q=q^8,z=(q⁻¹)^3`. All bilateral exponents are retained
as integers. Their nonnegativity and convergence are established explicitly.
-/

namespace RNotes.PartII.Chapter06.Entry_6_5_2
open RNotes
open scoped BigOperators
noncomputable section

private theorem norm_zpow_le_geometric (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℤ) (n : ℕ) (hk : (n : ℤ) ≤ k) : ‖q^k‖ ≤ ‖q‖^n := by
  have hk0 : 0 ≤ k := by omega
  have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have hn : n ≤ k.toNat := by omega
  rw [← hcast, zpow_natCast, norm_pow]
  rw [show k.toNat = n+(k.toNat-n) by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) n)
    (pow_le_one₀ (norm_nonneg q) hq.le)

/-- Every source bilateral lane is absolutely summable. Both the positive
and negative integer half-lines admit the same geometric majorant. -/
theorem quadraticLane_summable (q : ℂ) (hq : ‖q‖ < 1)
    (c : ℤ) (hc0 : 0 ≤ c) (hc11 : c ≤ 11) :
    Summable (fun n : ℤ => q^(12*n^2+c*n)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded
    intro n
    apply norm_zpow_le_geometric q hq _ n
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have hc := mul_nonneg hc0 hn
    have hs : (n : ℤ) ≤ (n : ℤ)^2 := by nlinarith
    nlinarith
  · apply (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded
    intro n
    apply norm_zpow_le_geometric q hq _ n
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have hc := mul_le_mul_of_nonneg_right hc11 hn
    have hs : (n : ℤ) ≤ (n : ℤ)^2 := by nlinarith
    nlinarith

/-- At the zero base only the index zero survives in each source lane. -/
theorem quadraticLane_zero (c : ℤ) (hc0 : 0 ≤ c) (hc11 : c ≤ 11) :
    (∑' n : ℤ, (0 : ℂ)^(12*n^2+c*n)) = 1 := by
  rw [tsum_eq_single 0]
  · norm_num
  · intro n hn
    have hp : 0 < 12*n^2+c*n := by
      by_cases h : 0 ≤ n
      · have hn1 : 1 ≤ n := by omega
        have hc := mul_nonneg hc0 h
        nlinarith [sq_nonneg n]
      · have hn1 : n ≤ -1 := by omega
        have hc := mul_le_mul_of_nonpos_right hc11 (by omega : n ≤ 0)
        nlinarith [sq_nonneg (n+1)]
    exact zero_zpow _ (ne_of_gt hp)

private theorem quintuple_exponent_eight (n : ℤ) :
    8*(Upstream.quintupleTheoremSeriesExponentIndex n : ℤ) = 12*n^2+4*n := by
  rw [Upstream.quintupleTheoremSeriesExponentIndex_cast]
  have hdiv : (2 : ℤ) ∣ n*(3*n+1) := by
    have h := Int.two_dvd_mul_add_one n
    have h2 : (2 : ℤ) ∣ 2*n^2 := dvd_mul_right 2 (n^2)
    convert dvd_add h h2 using 1 <;> (try rfl); ring
  have h := Int.ediv_mul_cancel hdiv
  nlinarith


/-- Integer-exponent specialization of the quintuple term. The factor
`q^8` removes the triangular half-exponent exactly; the reciprocal parameter
introduces the two displayed linear shifts. -/
theorem quintuple_term_power (q : ℂ) (hq0 : q ≠ 0) (s n : ℤ) :
    Upstream.quintupleTheoremSeriesTerm (q^8) (q^(-s)) n =
      q^(12*n^2+(4-3*s)*n) - q^(12*n^2+(4+3*s)*n+s) := by
  have hbase : (q^8)^Upstream.quintupleTheoremSeriesExponentIndex n =
      q^(12*n^2+4*n) := by
    rw [← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    exact quintuple_exponent_eight n
  rw [Upstream.quintupleTheoremSeriesTerm_formula, hbase]
  simp only [← zpow_mul, mul_sub, ← zpow_add₀ hq0]
  congr 1 <;> congr 1 <;> ring


/-- The first quintuple specialization is the first printed bilateral
numerator, with the second lane multiplied by exactly one power of q. -/
theorem first_quintuple_series (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Upstream.quintupleTheoremSeries (q^8) q⁻¹ =
      (∑' n : ℤ, firstThetaTerm q n) - q*(∑' n : ℤ, secondThetaTerm q n) := by
  have hterm (n : ℤ) : Upstream.quintupleTheoremSeriesTerm (q^8) q⁻¹ n =
      firstThetaTerm q n-q*secondThetaTerm q n := by
    have hraw := quintuple_term_power q hq0 1 n
    norm_num at hraw
    rw [hraw, firstThetaTerm, secondThetaTerm]
    congr 1
    rw [zpow_add₀ hq0, zpow_one]
    ring
  rw [Upstream.quintupleTheoremSeries_eq_tsum]
  simp_rw [hterm]
  have h1 : Summable (firstThetaTerm q) := by
    first | exact quadraticLane_summable q hq 1 (by norm_num) (by norm_num)
          | (have hsimpa_aux := quadraticLane_summable q hq 1 (by norm_num) (by norm_num); simp [firstThetaTerm] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := quadraticLane_summable q hq 1 (by norm_num) (by norm_num); simp [firstThetaTerm] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta firstThetaTerm; simpa [firstThetaTerm] using quadraticLane_summable q hq 1 (by norm_num) (by norm_num))
          | simpa [firstThetaTerm] using quadraticLane_summable q hq 1 (by norm_num) (by norm_num)
  have h2 : Summable (secondThetaTerm q) := quadraticLane_summable q hq 7 (by norm_num) (by norm_num)
  rw [h1.tsum_sub (h2.mul_left q), tsum_mul_left]

private noncomputable def reflectedShift : ℤ ≃ ℤ :=
  (Equiv.neg ℤ).trans (Equiv.addRight (-1))

private theorem reflectedShift_apply (n : ℤ) : reflectedShift n = -n-1 := by
  simp [reflectedShift]
  ring

/-- The second quintuple specialization uses integer negation in its first
lane and `n ↦ -n-1` in its second. The resulting external factor is q². -/
theorem third_quintuple_series (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Upstream.quintupleTheoremSeries (q^8) ((q⁻¹)^3) =
      (∑' n : ℤ, thirdThetaTerm q n) - q^2*(∑' n : ℤ, fourthThetaTerm q n) := by
  have hterm (n : ℤ) : Upstream.quintupleTheoremSeriesTerm (q^8) ((q⁻¹)^3) n =
      thirdThetaTerm q (-n)-q^2*fourthThetaTerm q (reflectedShift n) := by
    have hraw := quintuple_term_power q hq0 3 n
    norm_num [zpow_neg, inv_pow] at hraw
    try simp only [zpow_ofNat] at hraw
    rw [inv_pow, hraw, thirdThetaTerm, fourthThetaTerm, reflectedShift_apply]
    congr 1
    · congr 1
      ring
    · rw [← zpow_natCast q 2, ← zpow_add₀ hq0]
      congr 1
      ring
  have h3 := (quadraticLane_summable q hq 5 (by norm_num) (by norm_num)).comp_injective
    (Equiv.neg ℤ).injective
  have h4 := (quadraticLane_summable q hq 11 (by norm_num) (by norm_num)).comp_injective
    reflectedShift.injective
  change Summable (fun n => thirdThetaTerm q (-n)) at h3
  change Summable (fun n => fourthThetaTerm q (reflectedShift n)) at h4
  rw [Upstream.quintupleTheoremSeries_eq_tsum]
  simp_rw [hterm]
  rw [h3.tsum_sub (h4.mul_left (q^2)), tsum_mul_left]
  have hneg : (∑' n : ℤ, thirdThetaTerm q (-n)) = ∑' n : ℤ, thirdThetaTerm q n := by
    simp
  rw [hneg, reflectedShift.tsum_eq (fourthThetaTerm q)]


/-- The first five-factor product becomes exactly the first printed
bilateral numerator under the nondegenerate quintuple identity. -/
theorem first_numerator_bridge (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q^2)*ramanujanTheta (q^5) (q^3) =
      (∑' n : ℤ, firstThetaTerm q n)-q*(∑' n : ℤ, secondThetaTerm q n) := by
  rw [Entry_6_5_2_QuintupleProducts.first_product_bridge q hq hq0,
    Upstream.quintupleTheorem_identity _ _ _ (pow_ne_zero 8 hq0) (inv_ne_zero hq0),
    first_quintuple_series q hq hq0]
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- The second five-factor product becomes the third printed numerator,
with its separate q²-prefactored bilateral lane. -/
theorem third_numerator_bridge (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q^2)*ramanujanTheta (q^7) q =
      (∑' n : ℤ, thirdThetaTerm q n)-q^2*(∑' n : ℤ, fourthThetaTerm q n) := by
  rw [Entry_6_5_2_QuintupleProducts.third_product_bridge q hq hq0,
    Upstream.quintupleTheorem_identity _ _ _ (pow_ne_zero 8 hq0)
      (pow_ne_zero 3 (inv_ne_zero hq0)), third_quintuple_series q hq hq0]
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- On the punctured disk the phi denominator converts the quintuple
numerator into the already proved even theta quotient. -/
theorem part01_of_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    part01LiteralStatement q := by
  have h2 := part02 q hq
  unfold part02LiteralStatement at h2
  unfold part01LiteralStatement
  rw [h2, ← first_numerator_bridge q hq hq0, phiNeg_eq_odd_mul_euler q hq hq0]
  have he := eulerPochhammerInfinity_ne_zero q hq
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have ho := qPochhammerInfinity_ne_zero_of_norm_lt_one q (q^2) hq hq2
  field_simp [he, ho]

/-- The odd theta quotient similarly gives the third formula after its
second quintuple numerator bridge. -/
theorem part03_of_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    part03LiteralStatement q := by
  have h4 := part04 q hq
  unfold part04LiteralStatement dSeries at h4
  unfold part03LiteralStatement
  rw [h4, ← third_numerator_bridge q hq hq0, phiNeg_eq_odd_mul_euler q hq hq0]
  have he := eulerPochhammerInfinity_ne_zero q hq
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have ho := qPochhammerInfinity_ne_zero_of_norm_lt_one q (q^2) hq hq2
  field_simp [he, ho]

/-- The first source formula on the full disk. At q=0 each bilateral lane
has only its index-zero term, and the q-prefactored lane vanishes. -/
theorem part01 (q : ℂ) (hq : ‖q‖ < 1) : part01LiteralStatement q := by
  by_cases hq0 : q = 0
  · subst q
    have h2 := part02 0 (by norm_num)
    unfold part02LiteralStatement at h2
    simp [ramanujanTheta_right_zero, qPochhammerInfinity, qPochhammerFactor] at h2
    unfold part01LiteralStatement
    rw [h2]
    have h1 : (∑' n : ℤ, firstThetaTerm 0 n) = 1 := by
      simpa [firstThetaTerm] using quadraticLane_zero 1 (by norm_num) (by norm_num)
    simp [h1, phiNeg, ramanujanTheta_right_zero]
  · exact part01_of_ne_zero q hq hq0

/-- The third source formula on the full disk, with q=0 checked before any
reciprocal quintuple parameter is introduced. -/
theorem part03 (q : ℂ) (hq : ‖q‖ < 1) : part03LiteralStatement q := by
  by_cases hq0 : q = 0
  · subst q
    have h4 := part04 0 (by norm_num)
    unfold part04LiteralStatement dSeries at h4
    simp [ramanujanTheta_right_zero, qPochhammerInfinity, qPochhammerFactor] at h4
    unfold part03LiteralStatement
    rw [h4]
    have h3 : (∑' n : ℤ, thirdThetaTerm 0 n) = 1 :=
      quadraticLane_zero 5 (by norm_num) (by norm_num)
    simp [h3, phiNeg, ramanujanTheta_right_zero]
  · exact part03_of_ne_zero q hq hq0

/-- Every denominator in the four literal displays is nonzero on the
printed disk. Thus the final identities have ordinary quotient semantics,
including the zero base, with no extra regularity premise. -/
theorem literalAdmissible_of_printedDomain (q : ℂ) (hq : printedDomain q) :
    LiteralAdmissible q := by
  refine ⟨?_, ?_, ?_, eulerPochhammerInfinity_ne_zero q hq⟩
  · intro n
    exact finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2*n)
  · intro n
    exact finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2*n+1)
  · by_cases hq0 : q = 0
    · subst q
      simp [phiNeg, ramanujanTheta_right_zero]
    · exact phiNeg_ne_zero q hq hq0

/-- All four linked source formulas, (6.5.7)--(6.5.10), with their original
bilateral/unilateral index sets and on the full printed complex disk. The
single conjunction preserves the source's one-item grouping. -/
theorem entry (q : ℂ) (hq : printedDomain q) :
    part01LiteralStatement q ∧ part02LiteralStatement q ∧
      part03LiteralStatement q ∧ part04LiteralStatement q :=
  ⟨part01 q hq, part02 q hq, part03 q hq, part04 q hq⟩

end
end RNotes.PartII.Chapter06.Entry_6_5_2


