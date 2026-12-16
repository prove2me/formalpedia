-- Prove2me | Definitions.hex_16.hex_25.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Fubini
-- name    : RNotes_PartII_Chapter06_Entry_6_5_3_Fubini
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:08:18.207333+00:00
-- url     : https://prove2.me/theorems/162534e5-20f6-57fa-a32d-ef82297389a0
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_3_Fubini
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_3_Fubini` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_3_Fubini of the rnote repository at ff7e780a.

import Definitions.hex_b0.hex_9d.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Expansion
import Definitions.hex_d4.hex_79.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Finite
import Definitions.hex_db.hex_61.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Inner
import Definitions.hex_e6.hex_5d.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Products
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Absolutely convergent rearrangements for Entry 6.5.3

The right Euler double series is regrouped by total parameter degree.
Its antidiagonal is the finite triangular convolution. All regroupings use
absolute summability proved before identifying the coefficients.
-/
namespace RNotes.PartII.Chapter06.Entry_6_5_3_Fubini
open RNotes Entry_6_5_3_Expansion Entry_6_5_3_Finite
open scoped BigOperators
noncomputable section

/-- The signed square-Gaussian monomial at total parameter degree `m`. -/
def monomial (a q : ℂ) (m : ℕ) : ℂ := (-1:ℂ)^m*a^m*q^(m^2)

/-- A right antidiagonal equals the finite convolution, including its exact
sign and square exponent. Natural subtraction is used only under `j ≤ m`. -/
theorem rightDouble_antidiagonal (a q : ℂ) (hq0 : q ≠ 0) (m : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, rightDoubleTerm a q p.1 p.2) =
      monomial a q m * B q m := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,B,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hdeg : j+(m-j)=m := Nat.add_sub_of_le hjm
  have ha : a^j*a^(m-j)=a^m := by rw [← pow_add,hdeg]
  have hq : q^(2*j^2)*q^((m-j)^2)*q^(2*j*(m-j)) = q^(m^2)*q^(j^2) := by
    rw [← pow_add,← pow_add,← pow_add]
    congr 1
    nlinarith [hdeg]
  have hs : (-1:ℂ)^(m-j)=(-1:ℂ)^m*(-1:ℂ)^j := by
    have hp : (-1:ℂ)^j*(-1:ℂ)^j=1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = (-1:ℂ)^(m-j)*((-1:ℂ)^j*(-1:ℂ)^j) := by rw [hp,mul_one]
      _ = _ := by
        conv_rhs => rw [← hdeg,pow_add]
        ring
  unfold rightDoubleTerm
  rw [coefficient_eq a q hq0]
  unfold monomial term D
  rw [hs]
  calc
    _ = ((-1:ℂ)^m*(-1:ℂ)^j)*(a^j*a^(m-j))*
        (q^(2*j^2)*q^((m-j)^2)*q^(2*j*(m-j))) /
        Upstream.finiteQPoch (q^2) (q^2) (m-j) := by ring
    _ = _ := by rw [ha,hq]; ring

/-- Regrouping the absolutely convergent right double series identifies
its sum with the finite convolution coefficient series. -/
theorem rightSeries_eq_convolution (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, continuedRightTerm a q n) =
      ∑' m : ℕ, monomial a q m*B q m := by
  have hd := rightDoubleTerm_summable a q hq
  calc
    _ = ∑' n : ℕ, ∑' k : ℕ, rightDoubleTerm a q n k :=
      tsum_congr (fun n => (rightDouble_row a q hq hq0 n).symm)
    _ = ∑' p : ℕ × ℕ, Function.uncurry (rightDoubleTerm a q) p :=
      hd.hasSum.prod_fiberwise (fun n => (hd.prod_factor n).hasSum) |>.tsum_eq
    _ = ∑' m : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        Function.uncurry (rightDoubleTerm a q) p :=
      Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hd
    _ = _ := tsum_congr (fun m => rightDouble_antidiagonal a q hq0 m)

/-- A left column exposes the q-power argument of the one-variable inner
series, with the same coefficient used in the right antidiagonal. -/
theorem leftDouble_column (a q : ℂ) (m : ℕ) :
    (∑' n : ℕ, leftDoubleTerm a q n m) =
      coefficient a q m*Entry_6_5_3_Inner.innerF q (q^(2*m+1)) := by
  rw [Entry_6_5_3_Inner.innerF,← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold leftDoubleTerm Entry_6_5_3_Inner.E
  have hp : q^n*q^(2*n*m)=(q^(2*m+1))^n := by
    rw [← pow_add,← pow_mul]
    congr 1
    ring
  calc
    _ = coefficient a q m*(q^n*q^(2*n*m))/Upstream.finiteQPoch (-q) q n := by ring
    _ = _ := by rw [hp]; ring

/-- Substituting the finite inner evaluation and triangular identity gives
an equality of actual coefficient rows, before any infinite summation. -/
theorem column_identity (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℕ) :
    coefficient a q m*Entry_6_5_3_Inner.innerF q (q^(2*m+1)) =
      2*(monomial a q m*B q m) -
        (qPochhammerInfinity (-q) q)⁻¹*Entry_6_5_3.secondRightTerm a q m := by
  rw [Entry_6_5_3_Inner.innerF_odd q hq,coefficient_eq a q hq0 m,even_split]
  have ht := triangular_identity q hq m
  change O q m*(∑ j ∈ Finset.range (2*m+1), (-1:ℂ)^j/P q j)=B q m at ht
  rw [← ht]
  unfold monomial Entry_6_5_3.secondRightTerm O
  have hD := D_ne_zero q hq m
  change Upstream.finiteQPoch (q^2) (q^2) m ≠ 0 at hD
  unfold D
  field_simp [hD]
  ring

set_option maxHeartbeats 600000 in
/-- Absolute summability survives antidiagonal grouping of the right double
series; this supplies the hypothesis for splitting the coefficient sum. -/
theorem convolution_summable (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (fun m : ℕ => monomial a q m*B q m) := by
  let e : (Σ m : ℕ, Finset.HasAntidiagonal.antidiagonal m) ≃ ℕ × ℕ := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hd := rightDoubleTerm_summable a q hq
  have hs : Summable (fun x : Σ m : ℕ, Finset.HasAntidiagonal.antidiagonal m =>
      Function.uncurry (rightDoubleTerm a q) (x.2 : ℕ × ℕ)) := e.summable_iff.mpr hd
  have ho := hs.sigma' (fun _ => (hasSum_fintype _).summable)
  apply ho.congr
  intro m
  calc
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, rightDoubleTerm a q p.1 p.2 := by
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal m) (Function.uncurry (rightDoubleTerm a q))
    _ = _ := rightDouble_antidiagonal a q hq0 m

/-- The last printed partial-theta series is summable on the full parameter
domain: its finite odd products are bounded and its square exponent dominates
any fixed exponential parameter growth. -/
theorem secondRightTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Entry_6_5_3.secondRightTerm a q) := by
  have ht := tendsto_finiteQPoch_atTop q (q^2) (Chapter01.Heine.norm_sq_lt_one q hq)
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨0,rfl⟩)
  have hg := (Chapter04.Entry_4_2_1.summable_pow_mul_square ‖a‖ q (norm_nonneg a) hq).mul_left C
  apply hg.of_norm_bounded
  intro n
  simp only [Entry_6_5_3.secondRightTerm,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  calc
    _ ≤ C*‖a‖^n*‖q‖^(n^2) := by gcongr; exact hC _ ⟨n,rfl⟩
    _ = _ := by ring

/-- Euler expansion and Fubini identify the complete left series with its
inner-series coefficient sum. -/
theorem leftSeries_eq_columns (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, continuedLeftTerm a q n) =
      ∑' m : ℕ, coefficient a q m*Entry_6_5_3_Inner.innerF q (q^(2*m+1)) := by
  have hd := leftDoubleTerm_summable a q hq
  calc
    _ = ∑' n : ℕ, ∑' m : ℕ, leftDoubleTerm a q n m :=
      tsum_congr (fun n => (leftDouble_row a q hq hq0 n).symm)
    _ = ∑' m : ℕ, ∑' n : ℕ, leftDoubleTerm a q n m := hd.tsum_comm.symm
    _ = _ := tsum_congr (leftDouble_column a q)

/-- The actual continued identity follows by evaluating each column,
splitting absolutely convergent series, and identifying the antidiagonal
convolution. No source identity or limiting equality is assumed. -/
theorem correctedIdentity_of_ne_zero (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, continuedLeftTerm a q n) =
      2*(∑' n : ℕ, continuedRightTerm a q n) -
        qPochhammerInfinity q (q^2)*Entry_6_5_3.secondRightSeries a q := by
  have hb := (convolution_summable a q hq hq0).mul_left (2:ℂ)
  have hs := (secondRightTerm_summable a q hq).mul_left
    ((qPochhammerInfinity (-q) q)⁻¹)
  rw [leftSeries_eq_columns a q hq hq0]
  calc
    _ = ∑' m : ℕ, (2*(monomial a q m*B q m) -
        (qPochhammerInfinity (-q) q)⁻¹*Entry_6_5_3.secondRightTerm a q m) :=
      tsum_congr (column_identity a q hq hq0)
    _ = 2*(∑' m : ℕ, monomial a q m*B q m) -
        (qPochhammerInfinity (-q) q)⁻¹*Entry_6_5_3.secondRightSeries a q := by
      rw [hb.tsum_sub hs,tsum_mul_left,tsum_mul_left]
      rfl
    _ = _ := by
      rw [← rightSeries_eq_convolution a q hq hq0,
        Entry_6_5_3_Products.odd_eq_one_div_negative q hq,one_div]

end
end RNotes.PartII.Chapter06.Entry_6_5_3_Fubini


