-- Prove2me | Definitions.hex_99.hex_ba.Def_RNotes_PartII_Chapter06_Entry_6_3_9_Proof
-- name    : RNotes_PartII_Chapter06_Entry_6_3_9_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:50:27.668643+00:00
-- url     : https://prove2.me/theorems/99ba4e45-c9b0-5eac-ac17-64a905a8a073
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_9_Proof
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_9_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_9_Proof of the rnote repository at 968ff9e5.

import Definitions.hex_1b.hex_cb.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Main
import Definitions.hex_4e.hex_04.Def_RNotes_PartII_Chapter06_Entry_6_3_9

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! # Entry 6.3.9 from the shared parameterized product-tail identity
Source: notebook p.29; printed pp.122--123; full-volume PDF pp.130--131.
The first partial-theta row is recovered by a finite even/odd grouping.
Ordinary quotients are restored only on their explicit denominator locus.
-/
namespace RNotes.PartII.Chapter06.Entry_6_3_9_Proof
open RNotes Filter Entry_6_3_15_Certificate Entry_6_3_15_Analytic Entry_6_3_15_Iteration Entry_6_3_15_Main
open Entry_6_6_1_Certificate (leftTail rightTail thetaProduct)
open scoped BigOperators Topology

/-- The actual product of the two source denominator products. -/
noncomputable def clearingProduct (a q : ℂ) :=
  qPochhammerInfinity (-a*q^2) (q^2)*qPochhammerInfinity (-(q^2/a)) (q^2)

/-- The continued identity uses genuine complementary product tails. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  continuedSeries a q=thetaProduct a (q^2)*Entry_6_3_9.thetaSeries a q-
    a*oddProduct q*Entry_6_3_9.cubicSeries a q

/-- The source first row has Gaussian decay for arbitrary complex parameter. -/
theorem thetaTerm_summable (a q : ℂ) (hq : ‖q‖<1) : Summable (Entry_6_3_9.thetaTerm a q) := by
  convert summable_thetaNatTerm (-a*q) q hq using 1 <;> (try rfl)
  funext n
  simp only [Entry_6_3_9.thetaTerm,thetaNatTerm,forward_triangular_eq_choose_add,pow_add,mul_pow]
  ring

/-- A consecutive even/odd pair is precisely the first shared theta summand. -/
theorem theta_pair (a q : ℂ) (n : ℕ) :
    Entry_6_3_9.thetaTerm a q (2*n)+Entry_6_3_9.thetaTerm a q (2*n+1)=phiTerm a q n := by
  have he : (2*n)*(2*n+1)/2=2*n^2+n := by
    have : (2*n)*(2*n+1)=2*(2*n^2+n) := by ring
    omega
  have ho : (2*n+1)*(2*n+1+1)/2=(2*n^2+n)+(2*n+1) := by
    have : (2*n+1)*(2*n+1+1)=2*((2*n^2+n)+(2*n+1)) := by ring
    omega
  simp only [Entry_6_3_9.thetaTerm,he,ho,phiTerm,pow_add,pow_mul]
  ring

/-- Finite grouping has no rearrangement or convergence assumption. -/
theorem finite_theta_pairs (a q : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (2*N),Entry_6_3_9.thetaTerm a q n)=∑ n ∈ Finset.range N,phiTerm a q n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=(2*N+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,add_assoc,theta_pair]

/-- Cofinal even cutoffs identify the two actual absolutely convergent rows. -/
theorem thetaSeries_eq_phi (a q : ℂ) (hq : ‖q‖<1) :
    Entry_6_3_9.thetaSeries a q=∑' n,phiTerm a q n := by
  have hsub : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n≤2*n; omega) tendsto_id
  have ht := (thetaTerm_summable a q hq).hasSum.tendsto_sum_nat.comp hsub
  have hp := (phiTerm_summable a q hq).hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique ht
  exact hp.congr' (Filter.Eventually.of_forall fun N => (finite_theta_pairs a q N).symm)

/-- The source cubic row is the shared correction row definitionally. -/
theorem cubicTerm_summable (a q : ℂ) (hq : ‖q‖<1) : Summable (Entry_6_3_9.cubicTerm a q) :=
  psiTerm_summable a q hq

/-- The source domain permits a zero first finite denominator: at
`a=-4,q=1/2`, the first factor of `(-a*q^2;q^2)_1` is zero. -/
theorem printedDomain_allows_denominator_zero :
    Entry_6_3_9.printedDomain (-4) (1/2 : ℂ) ∧
      ¬ Entry_6_3_9.LiteralAdmissible (-4) (1/2 : ℂ) := by
  constructor
  · norm_num [Entry_6_3_9.printedDomain, Complex.norm_real]
  · intro h
    have hbad := h.1 1
    norm_num [Upstream.finiteQPoch, RNotesQseries.qPoch] at hbad

/-- The clearing product is nonzero precisely where both source infinite
products are nonzero; the source regularity supplies these two conditions. -/
theorem clearingProduct_ne_zero (a q : ℂ) (hreg : Entry_6_3_9.LiteralAdmissible a q) :
    clearingProduct a q ≠ 0 := mul_ne_zero hreg.2.2.1 hreg.2.2.2

/-- Splitting both infinite products after the same finite index clears the
actual source summand. Scalar division is cancelled only under the literal
finite-prefix nonvanishing conditions. -/
theorem clearingProduct_mul_leftTerm (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_3_9.LiteralAdmissible a q) (n : ℕ) :
    clearingProduct a q*Entry_6_3_9.leftTerm a q n = continuedTerm a q n := by
  have hleft := qPochhammerInfinity_eq_finite_mul_shift (-a*q^2) (q^2) (norm_sq_lt q hq) n
  have hright := qPochhammerInfinity_eq_finite_mul_shift (-(q^2/a)) (q^2) (norm_sq_lt q hq) n
  have hl : (-a*q^2)*(q^2)^n = -(a*(q^2)^(n+1)) := by rw [pow_succ]; ring
  have hr : (-(q^2/a))*(q^2)^n = -((q^2)^(n+1)/a) := by rw [pow_succ]; ring
  rw [hl] at hleft
  rw [hr] at hright
  unfold clearingProduct Entry_6_3_9.leftTerm continuedTerm oddPrefix leftTail rightTail
  rw [hleft, hright]
  have halg (x y u v z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
      (x*u)*(y*v)*(z/(x*y)) = z*u*v := by field_simp [hx,hy]
  rw [show q^(2*n)=(q^2)^n by rw [pow_mul]]
  exact halg _ _ _ _ _ (hreg.1 n) (hreg.2.1 n)

/-- The literal series converges on its actual denominator locus, by the
proved absolute convergence of the cleared tail series and nonzero scalar
clearing product. This rules out reliance on Lean's totalized divergent sum. -/
theorem leftTerm_summable (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_3_9.LiteralAdmissible a q) : Summable (Entry_6_3_9.leftTerm a q) := by
  apply ((continuedTerm_summable a q hq).mul_left (clearingProduct a q)⁻¹).congr
  intro n
  rw [← clearingProduct_mul_leftTerm a q hq hreg]
  rw [← mul_assoc, inv_mul_cancel₀ (clearingProduct_ne_zero a q hreg), one_mul]

/-- Summing the actual finite-prefix/tail identities identifies the two
left series on the ordinary denominator locus, without assuming either
headline identity. -/
theorem clearingProduct_mul_leftSeries (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_3_9.LiteralAdmissible a q) :
    clearingProduct a q*Entry_6_3_9.leftSeries a q = continuedSeries a q := by
  unfold Entry_6_3_9.leftSeries continuedSeries
  rw [← tsum_mul_left]
  exact tsum_congr (clearingProduct_mul_leftTerm a q hq hreg)

/-- The product-tail statement is equivalent to the printed quotient on
its exact ordinary locus. The finite-product bridge identifies the left
side, and only this final equivalence cancels the nonzero clearing product. -/
theorem relationToSource (a q : ℂ) (hq : ‖q‖ < 1)
    (hreg : Entry_6_3_9.LiteralAdmissible a q) :
    correctedStatement a q ↔ Entry_6_3_9.literalStatement a q := by
  have hD := clearingProduct_ne_zero a q hreg
  have htheta : thetaProduct a (q^2) = (1+a)*clearingProduct a q := by
    unfold thetaProduct clearingProduct
    ring
  unfold correctedStatement Entry_6_3_9.literalStatement
  rw [← clearingProduct_mul_leftSeries a q hq hreg, htheta]
  change clearingProduct a q*Entry_6_3_9.leftSeries a q =
    (1+a)*clearingProduct a q*Entry_6_3_9.thetaSeries a q - a*oddProduct q*Entry_6_3_9.cubicSeries a q ↔
    Entry_6_3_9.leftSeries a q = (1+a)*Entry_6_3_9.thetaSeries a q -
      (a*oddProduct q/clearingProduct a q)*Entry_6_3_9.cubicSeries a q
  constructor <;> intro h <;> field_simp [hD] at * <;> linear_combination h

/-- The shared actual-series identity proves the source continuation on its full domain. -/
theorem correctedIdentity (a q : ℂ) (hdom : Entry_6_3_9.printedDomain a q) : correctedStatement a q := by
  unfold correctedStatement
  rw [thetaSeries_eq_phi a q hdom.1]
  exact parameter_identity a q hdom.2 hdom.1

/-- On the ordinary locus the true continuation recovers the printed quotient. -/
theorem entry (a q : ℂ) (hdom : Entry_6_3_9.printedDomain a q)
    (hreg : Entry_6_3_9.LiteralAdmissible a q) : Entry_6_3_9.literalStatement a q :=
  (relationToSource a q hdom.1 hreg).mp (correctedIdentity a q hdom)

end RNotes.PartII.Chapter06.Entry_6_3_9_Proof


