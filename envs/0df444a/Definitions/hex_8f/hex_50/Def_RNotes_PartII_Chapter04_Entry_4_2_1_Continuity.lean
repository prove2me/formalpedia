-- Prove2me | Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity
-- name    : RNotes_PartII_Chapter04_Entry_4_2_1_Continuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:48:05.190529+00:00
-- url     : https://prove2.me/theorems/8f509d9e-c247-52a8-8853-29ecd8b52edb
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_1_Continuity
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_1_Continuity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_1_Continuity of the rnote repository at 10f18208.

import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6
import Definitions.hex_cd.hex_11.Def_RNotes_PartII_Chapter04_Entry_4_2_1
import Mathlib.Topology.Algebra.Module.Cardinality

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.1: removal of exceptional parameters

The Bailey-chain proof is literal away from the countable set where one of
the factors `1-a*q^m` vanishes.  Both continued sides are continuous in `a`,
so density of the complement removes every exceptional parameter, including
the removable value `a=1`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_1

open RNotes
open Filter
open scoped Topology

theorem summable_pow_mul_square
    (K : ℝ) (q : ℂ) (hK : 0 ≤ K) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => K ^ n * ‖q ^ (n ^ 2)‖) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have ht := (summable_thetaNatTerm (((K : ℝ) : ℂ) * q) (q ^ 2) hq2).norm
  apply ht.congr
  intro n
  simp only [thetaNatTerm, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hK, mul_pow]
  have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  rw [← pow_mul]
  calc
    K ^ n * ‖q‖ ^ n * ‖q‖ ^ (2 * Nat.choose n 2) =
        K ^ n * ‖q‖ ^ (n + 2 * Nat.choose n 2) := by
      rw [show K ^ n * ‖q‖ ^ n * ‖q‖ ^ (2 * Nat.choose n 2) =
        K ^ n * (‖q‖ ^ n * ‖q‖ ^ (2 * Nat.choose n 2)) by ring,
        ← pow_add]
    _ = K ^ n * ‖q‖ ^ (n ^ 2) := by rw [show n + 2 * Nat.choose n 2 = n ^ 2 by omega]

theorem summable_pow_mul_doubleSquare
    (K : ℝ) (q : ℂ) (hK : 0 ≤ K) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => K ^ n * ‖q ^ (2 * n ^ 2)‖) := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have ht :=
    (summable_thetaNatTerm (((K : ℝ) : ℂ) * q ^ 2) (q ^ 4) hq4).norm
  apply ht.congr
  intro n
  simp only [thetaNatTerm, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hK, mul_pow]
  rw [← pow_mul, ← pow_mul]
  have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  calc
    K ^ n * ‖q‖ ^ (2 * n) * ‖q‖ ^ (4 * Nat.choose n 2) =
        K ^ n * ‖q‖ ^ (2 * n + 4 * Nat.choose n 2) := by
      rw [show K ^ n * ‖q‖ ^ (2 * n) * ‖q‖ ^ (4 * Nat.choose n 2) =
        K ^ n * (‖q‖ ^ (2 * n) * ‖q‖ ^ (4 * Nat.choose n 2)) by ring,
        ← pow_add]
    _ = K ^ n * ‖q‖ ^ (2 * n ^ 2) := by
      congr 2
      omega

theorem continuous_leftSeries (q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => leftSeries a q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have haBall : a ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R]
    linarith
  have hinf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cinv, hCinv⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hinf
  have hmajor : Summable (fun n : ℕ =>
      Cinv * (R ^ n * ‖q ^ (n ^ 2)‖)) :=
    (summable_pow_mul_square R q hR0 hq).mul_left Cinv
  have hcont : ContinuousOn
      (fun z : ℂ => ∑' n : ℕ, leftTerm z q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      exact (((continuous_id.pow n).mul continuous_const).div_const _).continuousOn
    · exact hmajor
    · intro n z hz
      have hzR : ‖z‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [leftTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
      have hzpow := pow_le_pow_left₀ (norm_nonneg z) hzR n
      have hcoeff : ‖z‖ ^ n * ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤
          R ^ n * Cinv :=
        mul_le_mul hzpow (hCinv n) (norm_nonneg _) (pow_nonneg hR0 n)
      calc
        ‖z‖ ^ n * ‖q ^ n ^ 2‖ *
            ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤
          R ^ n * ‖q ^ n ^ 2‖ * Cinv := by
          rw [show ‖z‖ ^ n * ‖q ^ n ^ 2‖ *
              ‖(Upstream.finiteQPoch q q n)⁻¹‖ =
            (‖z‖ ^ n * ‖(Upstream.finiteQPoch q q n)⁻¹‖) *
              ‖q ^ n ^ 2‖ by ring,
            show R ^ n * ‖q ^ n ^ 2‖ * Cinv =
              (R ^ n * Cinv) * ‖q ^ n ^ 2‖ by ring]
          exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
        _ = Cinv * (R ^ n * ‖q ^ n ^ 2‖) := by ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

theorem continuous_aqPochhammerInfinity (q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => qPochhammerInfinity (a * q) q) := by
  have hEuler := Chapter01.Entry_1_4_6.differentiable_eulerParameterSeries q hq
  have hcomp : Continuous (fun a : ℂ =>
      Chapter01.Entry_1_4_6.eulerParameterSeries q (-a)) :=
    hEuler.continuous.comp continuous_id.neg
  convert hcomp using 1 <;> (try rfl)
  funext a
  simpa using
    (Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product q (-a) hq).symm

theorem continuous_thirdSeries (q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => thirdSeries a q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let K : ℝ := (1 + R * ‖q‖) * R ^ 2
  let D : ℝ := 1 + R ^ 2
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have haBall : a ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R]
    linarith
  have hinf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cinv, hCinv⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hinf
  have hCinv0 : 0 ≤ Cinv :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCinv 0)
  have hmajor : Summable (fun n : ℕ =>
      (Cinv * D) * (K ^ n * ‖q‖ ^ (2 * n ^ 2))) := by
    simpa only [norm_pow] using
      (summable_pow_mul_doubleSquare K q hK0 hq).mul_left (Cinv * D)
  have hcont : ContinuousOn
      (fun z : ℂ => ∑' n : ℕ, thirdTerm z q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      unfold thirdTerm baseTerm
      have hp : Continuous (fun z : ℂ => Upstream.finiteQPoch (z * q) q n) := by
        rw [continuous_iff_continuousAt]
        intro z
        exact
          (Chapter01.EntirePochSeries.hasDerivAt_finiteQPoch_parameter
            q q z n).continuousAt
      exact (((((continuous_const.mul hp).mul (continuous_id.pow (2 * n))).mul
        continuous_const).div_const _).mul
          (continuous_const.sub ((continuous_id.pow 2).mul continuous_const))).continuousOn
    · exact hmajor
    · intro n z hz
      have hzR : ‖z‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hpoch := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
        q q z R hq hR0 hzR n
      have hzpow : ‖z‖ ^ (2 * n) ≤ R ^ (2 * n) :=
        pow_le_pow_left₀ (norm_nonneg z) hzR (2 * n)
      have hqextra : ‖q‖ ^ (Nat.choose n 2 + n) ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      have hqfactor : ‖q ^ (4 * n + 2)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hfactor : ‖1 - z ^ 2 * q ^ (4 * n + 2)‖ ≤ D := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 * q ^ (4 * n + 2)‖ := norm_sub_le _ _
          _ ≤ 1 + R ^ 2 := by
            rw [norm_one, norm_mul, norm_pow]
            have hzsq : ‖z‖ ^ 2 ≤ R ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg z) hzR 2
            have hmul :=
              mul_le_mul hzsq hqfactor (norm_nonneg _) (sq_nonneg R)
            linarith
          _ = D := rfl
      rw [thirdTerm, baseTerm, div_eq_mul_inv]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
      rw [show 2 * n ^ 2 + Nat.choose n 2 + n =
          2 * n ^ 2 + (Nat.choose n 2 + n) by omega,
        pow_add]
      have hPZ :
          ‖Upstream.finiteQPoch (z * q) q n‖ * ‖z‖ ^ (2 * n) ≤
            (1 + R * ‖q‖) ^ n * R ^ (2 * n) :=
        mul_le_mul hpoch hzpow (pow_nonneg (norm_nonneg z) _)
          (by positivity)
      have hPZE :
          ‖Upstream.finiteQPoch (z * q) q n‖ * ‖z‖ ^ (2 * n) *
              ‖q‖ ^ (Nat.choose n 2 + n) ≤
            (1 + R * ‖q‖) ^ n * R ^ (2 * n) * 1 :=
        mul_le_mul hPZ hqextra (pow_nonneg (norm_nonneg q) _) (by positivity)
      have hPZEI :
          ‖Upstream.finiteQPoch (z * q) q n‖ * ‖z‖ ^ (2 * n) *
                ‖q‖ ^ (Nat.choose n 2 + n) *
              ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤
            (1 + R * ‖q‖) ^ n * R ^ (2 * n) * 1 * Cinv :=
        mul_le_mul hPZE (hCinv n) (norm_nonneg _) (by positivity)
      have hcoeff :
          ‖Upstream.finiteQPoch (z * q) q n‖ * ‖z‖ ^ (2 * n) *
                  ‖q‖ ^ (Nat.choose n 2 + n) *
                ‖(Upstream.finiteQPoch q q n)⁻¹‖ *
              ‖1 - z ^ 2 * q ^ (4 * n + 2)‖ ≤
            (1 + R * ‖q‖) ^ n * R ^ (2 * n) * 1 * Cinv * D :=
        mul_le_mul hPZEI hfactor (norm_nonneg _) (by positivity)
      calc
        _ = ‖q‖ ^ (2 * n ^ 2) *
            (‖Upstream.finiteQPoch (z * q) q n‖ * ‖z‖ ^ (2 * n) *
                ‖q‖ ^ (Nat.choose n 2 + n) *
              ‖(Upstream.finiteQPoch q q n)⁻¹‖ *
                ‖1 - z ^ 2 * q ^ (4 * n + 2)‖) := by ring
        _ ≤ ‖q‖ ^ (2 * n ^ 2) *
            ((1 + R * ‖q‖) ^ n * R ^ (2 * n) * 1 * Cinv * D) :=
          mul_le_mul_of_nonneg_left hcoeff (pow_nonneg (norm_nonneg q) _)
        _ = (Cinv * D) * (K ^ n * ‖q‖ ^ (2 * n ^ 2)) := by
          dsimp [K]
          rw [mul_pow]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

theorem continuous_middleSeries (q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => middleSeries a q) := by
  have heq : (fun a : ℂ => middleSeries a q) = fun a => thirdSeries a q := by
    funext a
    exact second_identity a q hq
  rw [heq]
  exact continuous_thirdSeries q hq

def exceptionalParameters (q : ℂ) : Set ℂ :=
  {a | ∃ m : ℕ, 1 - a * q ^ m = 0}

theorem exceptionalParameters_countable (q : ℂ) :
    (exceptionalParameters q).Countable := by
  apply (Set.countable_range fun m : ℕ => (q ^ m)⁻¹).mono
  intro a ha
  rcases ha with ⟨m, hm⟩
  have hamul : a * q ^ m = 1 := (sub_eq_zero.mp hm).symm
  have hqpow : q ^ m ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hamul
    exact zero_ne_one hamul
  refine ⟨m, ?_⟩
  have haeq : a = (q ^ m)⁻¹ := by calc
    a = a * (q ^ m * (q ^ m)⁻¹) := by rw [mul_inv_cancel₀ hqpow, mul_one]
    _ = (a * q ^ m) * (q ^ m)⁻¹ := by ring
    _ = (q ^ m)⁻¹ := by rw [hamul, one_mul]
  exact haeq.symm

theorem regularParameters_dense (q : ℂ) :
    Dense (exceptionalParameters q)ᶜ :=
  (exceptionalParameters_countable q).dense_compl ℂ

theorem pairRegular_of_not_mem_exceptional
    (a q : ℂ) (hq : ‖q‖ < 1) (ha : a ∉ exceptionalParameters q) :
    PairRegular a q := by
  refine ⟨hq, fun m hm => ?_⟩
  exact ha ⟨m, hm⟩

/-- Continuity across the countable exceptional set removes all temporary
nonvanishing hypotheses from the first Bailey-chain equality. -/
theorem first_identity (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (a * q) q * leftSeries a q = middleSeries a q := by
  let f : ℂ → ℂ := fun z => qPochhammerInfinity (z * q) q * leftSeries z q
  let g : ℂ → ℂ := fun z => middleSeries z q
  have hf : Continuous f :=
    (continuous_aqPochhammerInfinity q hq).mul (continuous_leftSeries q hq)
  have hg : Continuous g := continuous_middleSeries q hq
  have hd := (regularParameters_dense q).denseRange_val
  have heq : f = g := by
    apply hd.equalizer hf hg
    funext z
    exact first_identity_regularized z q
      (pairRegular_of_not_mem_exceptional z q hq z.property)
  exact congrFun heq a

noncomputable def statement (a q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) q * leftSeries a q = middleSeries a q ∧
    middleSeries a q = thirdSeries a q

/-- The display under Lean's literal division semantics.  The source intends
the middle quotient by `1-a` to be continued at `a=1`. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) q * leftSeries a q =
      printedMiddleSeries a q ∧
    printedMiddleSeries a q = thirdSeries a q

theorem middleSeries_eq_printedMiddleSeries
    (a q : ℂ) (ha : a ≠ 1) :
    middleSeries a q = printedMiddleSeries a q := by
  have ha' : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  calc
    middleSeries a q = genericMiddleSeries a q :=
      middleSeries_eq_genericMiddleSeries a q ha'
    _ = printedMiddleSeries a q :=
      (printedMiddleSeries_eq_genericMiddleSeries a q).symm

/-- At the removable parameter, the zeroth literal quotient is totalized to
zero, whereas its source-intended continuation has value one. -/
theorem printedMiddleTerm_one_zero (q : ℂ) :
    printedMiddleTerm 1 q 0 = 0 ∧ middleTerm 1 q 0 = 1 := by
  simp [printedMiddleTerm, middleTerm, regularizedAlphaCore,
    sourceMiddleExponent]

theorem statement_iff_literalStatement
    (a q : ℂ) (ha : a ≠ 1) :
    statement a q ↔ literalStatement a q := by
  rw [statement, literalStatement, middleSeries_eq_printedMiddleSeries a q ha]

/-- Entry 4.2.1 on its full printed parameter domain. -/
theorem identity (a q : ℂ) (hq : ‖q‖ < 1) : statement a q := by
  exact ⟨first_identity a q hq, second_identity a q hq⟩

end RNotes.PartII.Chapter04.Entry_4_2_1


