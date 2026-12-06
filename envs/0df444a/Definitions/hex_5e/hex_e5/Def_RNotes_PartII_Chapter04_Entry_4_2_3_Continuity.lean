-- Prove2me | Definitions.hex_5e.hex_e5.Def_RNotes_PartII_Chapter04_Entry_4_2_3_Continuity
-- name    : RNotes_PartII_Chapter04_Entry_4_2_3_Continuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:23:10.47684+00:00
-- url     : https://prove2.me/theorems/5ee55483-500f-5566-a0bd-71e337f5ed3c
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_3_Continuity
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_3_Continuity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_3_Continuity of the rnote repository at 10f18208.

import Definitions.hex_41.hex_4f.Def_RNotes_PartII_Chapter04_Entry_4_2_3_Finite
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6
import Mathlib.Topology.Algebra.Module.Cardinality

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.3: removal of Watson's auxiliary exceptional set

The direct terminating-Watson proof first establishes the identity away from
a countable set of values of the Watson parameter.  Both homogeneous series
are locally normally convergent in that parameter, so continuity removes the
extra proof-route restrictions without changing the source denominators.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_3

open RNotes
open Filter Topology

noncomputable section

theorem continuous_leftSeries_parameter
    (b c q : ℂ) (hq : chapterDomain q)
    (hc : DenominatorAdmissible c q) :
    Continuous (fun A : ℂ => leftSeries A b c q) := by
  rw [continuous_iff_continuousAt]
  intro A
  let R : ℝ := ‖A‖ + 1
  let K : ℝ := ‖b‖ + R
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hAclosed : A ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R]
    linarith
  obtain ⟨D, hDpos, hD⟩ :=
    Chapter01.Entry_1_3_2.exists_denominatorCoefficient_norm_bound
      (-c) q hq hc
  let z : ℂ := (K : ℂ) * q
  have hmajor : Summable (fun n : ℕ => D * ‖thetaNatTerm z q n‖) :=
    (summable_thetaNatTerm z q hq).norm.mul_left D
  have hcontinuous : ContinuousOn
      (fun X : ℂ => ∑' n : ℕ, leftTerm X b c q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      unfold leftTerm homogeneousPoch Chapter01.Entry_1_3_2.scaledFinitePoch
      fun_prop
    · exact hmajor
    · intro n X hX
      have hXR : ‖X‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hX
      have hH := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        b X q hq n
      have hH' : ‖homogeneousPoch X b q n‖ ≤ K ^ n := by
        have hsum : ‖b‖ + ‖X‖ ≤ ‖b‖ + R := by linarith
        calc
          _ ≤ (‖b‖ + ‖X‖) ^ n := by simpa [homogeneousPoch] using hH
          _ ≤ (‖b‖ + R) ^ n :=
            pow_le_pow_left₀ (by positivity) hsum n
          _ = K ^ n := rfl
      have htheta :
          K ^ n * ‖q ^ RNotesQseries.triangular n‖ =
            ‖thetaNatTerm z q n‖ := by
        dsimp [z]
        simp only [thetaNatTerm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hK0, mul_pow,
          RNotesQseries.triangular,
          RNotes.forward_triangular_eq_choose_add, pow_add]
        ring
      rw [leftTerm_eq_coefficient, norm_mul, norm_mul]
      calc
        ‖homogeneousPoch X b q n‖ *
              ‖q ^ RNotesQseries.triangular n‖ *
              ‖Chapter01.Entry_1_3_2.denominatorCoefficient (-c) q n‖ ≤
            (K ^ n * ‖q ^ RNotesQseries.triangular n‖) * D := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hH' (norm_nonneg _))
            (hD n) (norm_nonneg _) (by positivity)
        _ = D * ‖thetaNatTerm z q n‖ := by rw [htheta]; ring
  have hAopen : A ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hcontinuous.continuousAt
    (Metric.closedBall_mem_nhds_of_mem hAopen)

theorem continuous_rightSeries_parameter
    (b c q : ℂ) (hq : chapterDomain q)
    (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q) :
    Continuous (fun A : ℂ => rightSeries A b c q) := by
  rw [continuous_iff_continuousAt]
  intro A
  let R : ℝ := ‖A‖ + 1
  let B : ℝ := ‖b‖ + R
  let C : ℝ := ‖c‖ + R
  let K : ℝ := (1 + R) * B * C
  let D : ℝ := (1 + R) * K
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hAclosed : A ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R]
    linarith
  obtain ⟨CD, hCDpos, hCD⟩ :=
    exists_tripleDenominatorCoefficient_norm_bound b c q hq hb hc
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let z : ℂ := (K : ℂ) * q ^ 2
  have hmajor : Summable (fun n : ℕ => ((1 + R) * CD) *
      ‖thetaNatTerm z (q ^ 3) n‖) :=
    (summable_thetaNatTerm z (q ^ 3) hq3).norm.mul_left ((1 + R) * CD)
  have hcontinuous : ContinuousOn
      (fun X : ℂ => ∑' n : ℕ, rightTerm X b c q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      unfold rightTerm homogeneousPoch
        Chapter01.Entry_1_3_2.scaledFinitePoch
      fun_prop
    · exact hmajor
    · intro n X hX
      have hXR : ‖X‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hX
      have hP := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
        1 q X R hq hR0 hXR n
      have hHb := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        b X q hq n
      have hHc := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        c X q hq n
      have hHb' : ‖homogeneousPoch X b q n‖ ≤ B ^ n := by
        have hsum : ‖b‖ + ‖X‖ ≤ ‖b‖ + R := by linarith
        calc
          _ ≤ (‖b‖ + ‖X‖) ^ n := by simpa [homogeneousPoch] using hHb
          _ ≤ (‖b‖ + R) ^ n :=
            pow_le_pow_left₀ (by positivity) hsum n
          _ = B ^ n := rfl
      have hHc' : ‖homogeneousPoch X c q n‖ ≤ C ^ n := by
        have hsum : ‖c‖ + ‖X‖ ≤ ‖c‖ + R := by linarith
        calc
          _ ≤ (‖c‖ + ‖X‖) ^ n := by simpa [homogeneousPoch] using hHc
          _ ≤ (‖c‖ + R) ^ n :=
            pow_le_pow_left₀ (by positivity) hsum n
          _ = C ^ n := rfl
      have hfactor : ‖1 - X * q ^ (2 * n)‖ ≤ 1 + R := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖X * q ^ (2 * n)‖ := norm_sub_le _ _
          _ ≤ 1 + R := by
            rw [norm_one, norm_mul, norm_pow]
            have hqpow : ‖q‖ ^ (2 * n) ≤ 1 :=
              pow_le_one₀ (norm_nonneg q) hq.le
            simpa [add_comm] using add_le_add_left
              ((mul_le_mul_of_nonneg_right hXR (pow_nonneg (norm_nonneg q) _)).trans
                (mul_le_of_le_one_right hR0 hqpow)) 1
      have hP' : ‖Upstream.finiteQPoch X q n‖ ≤ (1 + R) ^ n := by
        simpa using hP
      have hcoefficient :
          ‖Upstream.finiteQPoch X q n‖ *
              ‖homogeneousPoch X b q n‖ *
              ‖homogeneousPoch X c q n‖ ≤ K ^ n := by
        calc
          _ ≤ (1 + R) ^ n * B ^ n * C ^ n := by
            exact mul_le_mul
              (mul_le_mul hP' hHb' (norm_nonneg _) (by positivity))
              hHc' (norm_nonneg _) (by positivity)
          _ = K ^ n := by dsimp [K]; rw [mul_pow, mul_pow]
      have htheta :
          K ^ n * ‖q ^ sourceExponent n‖ =
            ‖thetaNatTerm z (q ^ 3) n‖ := by
        have hz := congrArg norm (sourceWeight_eq_theta (K : ℂ) q n)
        simpa [z, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hK0] using hz
      rw [rightTerm_eq_coefficient]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
      have hcoefFactor :
          ‖Upstream.finiteQPoch X q n‖ *
                ‖homogeneousPoch X b q n‖ *
                ‖homogeneousPoch X c q n‖ *
                ‖1 - X * q ^ (2 * n)‖ ≤ K ^ n * (1 + R) := by
        exact mul_le_mul hcoefficient hfactor (norm_nonneg _) (by positivity)
      have hcoefWeight :
          ‖Upstream.finiteQPoch X q n‖ *
                  ‖homogeneousPoch X b q n‖ *
                  ‖homogeneousPoch X c q n‖ *
                  ‖1 - X * q ^ (2 * n)‖ * ‖q ^ sourceExponent n‖ ≤
              K ^ n * (1 + R) * ‖q ^ sourceExponent n‖ :=
        mul_le_mul_of_nonneg_right hcoefFactor (norm_nonneg _)
      have htotal := mul_le_mul hcoefWeight (hCD n) (norm_nonneg _) (by positivity)
      calc
        _ ≤ K ^ n * (1 + R) * ‖q ^ sourceExponent n‖ * CD := by
          simpa [mul_assoc] using htotal
        _ = ((1 + R) * CD) * ‖thetaNatTerm z (q ^ 3) n‖ := by
          rw [← htheta]
          ring
  have hAopen : A ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hcontinuous.continuousAt
    (Metric.closedBall_mem_nhds_of_mem hAopen)

theorem continuous_qPochhammerInfinity_parameter
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Continuous (fun A : ℂ => qPochhammerInfinity A q) := by
  have hseries :=
    (Chapter01.Entry_1_4_6.differentiable_eulerParameterSeries q hq).continuous
  have hcomp : Continuous (fun A : ℂ =>
      Chapter01.Entry_1_4_6.eulerParameterSeries q (-A / q)) := by
    fun_prop
  convert hcomp using 1 <;> (try rfl)
  funext A
  rw [Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product q (-A / q) hq]
  congr 2
  field_simp [hq0]

theorem continuous_prefactor_parameter
    (b q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Continuous (fun A : ℂ => prefactor A b q) := by
  unfold prefactor
  exact (continuous_qPochhammerInfinity_parameter q hq hq0).div_const _

/-- Values of the Watson parameter excluded by the conventional finite proof.
The continued identity itself has no singularity at these points. -/
def watsonExceptionalParameters (b c q : ℂ) : Set ℂ :=
  ({0, 1} : Set ℂ) ∪
    Set.range (fun m : ℕ => (q ^ (m + 1))⁻¹) ∪
    Set.range (fun m : ℕ => -c * (q ^ m)⁻¹) ∪
    Set.range (fun m : ℕ => -b * (q ^ m)⁻¹)

theorem watsonExceptionalParameters_countable (b c q : ℂ) :
    (watsonExceptionalParameters b c q).Countable := by
  unfold watsonExceptionalParameters
  exact ((((Set.countable_singleton (1 : ℂ)).insert 0).union
    (Set.countable_range fun m : ℕ => (q ^ (m + 1))⁻¹)).union
    (Set.countable_range fun m : ℕ => -c * (q ^ m)⁻¹)).union
    (Set.countable_range fun m : ℕ => -b * (q ^ m)⁻¹)

theorem watsonRegularParameters_dense (b c q : ℂ) :
    Dense (watsonExceptionalParameters b c q)ᶜ :=
  (watsonExceptionalParameters_countable b c q).dense_compl ℂ

theorem watsonProofRegular_of_not_mem_exceptional
    (A b c q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q)
    (hA : A ∉ watsonExceptionalParameters b c q) :
    WatsonProofRegular A b c q := by
  have hA0 : A ≠ 0 := by
    intro hz
    apply hA
    simp [watsonExceptionalParameters, hz]
  have hA1 : A ≠ 1 := by
    intro hz
    apply hA
    simp [watsonExceptionalParameters, hz]
  have hAq : Chapter01.QGauss.DenominatorAdmissible (A * q) q := by
    apply finiteQPoch_ne_zero_of_factors
    intro m
    change 1 - (A * q) * q ^ m ≠ 0
    intro hm
    have hmul : A * q ^ (m + 1) = 1 := by
      rw [pow_succ']
      simpa [mul_assoc] using (sub_eq_zero.mp hm).symm
    have hqpow : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
    have hvalue : A = (q ^ (m + 1))⁻¹ := by
      field_simp [hqpow]
      exact hmul
    apply hA
    simp only [watsonExceptionalParameters, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨m, hvalue.symm⟩))
  have hupperC : ∀ n, Upstream.finiteQPoch (-A / c) q n ≠ 0 := by
    apply finiteQPoch_ne_zero_of_factors
    intro m
    change 1 - (-A / c) * q ^ m ≠ 0
    intro hm
    have hmul : (-A / c) * q ^ m = 1 := (sub_eq_zero.mp hm).symm
    have hqpow : q ^ m ≠ 0 := pow_ne_zero _ hq0
    have hvalue : A = -c * (q ^ m)⁻¹ := by
      field_simp [hqpow]
      field_simp [hc0] at hmul
      calc
        A * q ^ m = -(-(A * q ^ m)) := by ring
        _ = -c := by rw [hmul]
    apply hA
    simp only [watsonExceptionalParameters, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact Or.inl (Or.inr ⟨m, hvalue.symm⟩)
  have hupperB : ∀ n, Upstream.finiteQPoch (-A / b) q n ≠ 0 := by
    apply finiteQPoch_ne_zero_of_factors
    intro m
    change 1 - (-A / b) * q ^ m ≠ 0
    intro hm
    have hmul : (-A / b) * q ^ m = 1 := (sub_eq_zero.mp hm).symm
    have hqpow : q ^ m ≠ 0 := pow_ne_zero _ hq0
    have hvalue : A = -b * (q ^ m)⁻¹ := by
      field_simp [hqpow]
      field_simp [hb0] at hmul
      calc
        A * q ^ m = -(-(A * q ^ m)) := by ring
        _ = -b := by rw [hmul]
    apply hA
    simp only [watsonExceptionalParameters, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact Or.inr ⟨m, hvalue.symm⟩
  exact ⟨hq, ⟨hA0, hq0, hb0, hc0, sub_ne_zero.mpr (Ne.symm hA1)⟩,
    hAq, hupperC, hupperB, hc, hb⟩

theorem statement_of_nonzero_parameters
    (A b c q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q) :
    statement A b c q := by
  let f : ℂ → ℂ := fun X => prefactor X b q * leftSeries X b c q
  let g : ℂ → ℂ := fun X => rightSeries X b c q
  have hf : Continuous f :=
    (continuous_prefactor_parameter b q hq hq0).mul
      (continuous_leftSeries_parameter b c q hq hc)
  have hg : Continuous g := continuous_rightSeries_parameter b c q hq hb hc
  have hd := (watsonRegularParameters_dense b c q).denseRange_val
  have heq : f = g := by
    apply hd.equalizer hf hg
    funext X
    exact statement_of_watsonProofRegular X b c q
      (watsonProofRegular_of_not_mem_exceptional
        X b c q hq hq0 hb0 hc0 hb hc X.property)
  unfold statement
  exact congrFun heq A

theorem denominatorAdmissible_qpow
    (q : ℂ) (hq : chapterDomain q) (M : ℕ) :
    DenominatorAdmissible (q ^ M) q := by
  intro n
  apply finiteQPoch_ne_zero_of_norm_lt_one
  · rw [norm_mul, norm_neg, norm_pow]
    have hpow : ‖q‖ ^ M ≤ 1 :=
      pow_le_one₀ (norm_nonneg q) hq.le
    exact (mul_le_of_le_one_left (norm_nonneg q) hpow).trans_lt hq
  · exact hq

theorem leftSeries_b_qpow_tendsto
    (A c q : ℂ) (hq : chapterDomain q)
    (hc : DenominatorAdmissible c q) :
    Tendsto (fun M : ℕ => leftSeries A (q ^ M) c q) atTop
      (nhds (leftSeries A 0 c q)) := by
  obtain ⟨D, hDpos, hD⟩ :=
    Chapter01.Entry_1_3_2.exists_denominatorCoefficient_norm_bound
      (-c) q hq hc
  let K : ℝ := 1 + ‖A‖
  let z : ℂ := (K : ℂ) * q
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hmajor : Summable (fun n : ℕ => D * ‖thetaNatTerm z q n‖) :=
    (summable_thetaNatTerm z q hq).norm.mul_left D
  have hpointwise (n : ℕ) :
      Tendsto (fun M : ℕ => leftTerm A (q ^ M) c q n) atTop
        (nhds (leftTerm A 0 c q n)) := by
    have hscaled := Chapter01.Entry_1_3_2.tendsto_scaledFinitePoch_a_qpow
      A q hq n
    have hconstant : Tendsto (fun _ : ℕ =>
        q ^ RNotesQseries.triangular n /
          (Upstream.finiteQPoch q q n *
            Upstream.finiteQPoch (-c * q) q n)) atTop
        (nhds (q ^ RNotesQseries.triangular n /
          (Upstream.finiteQPoch q q n *
            Upstream.finiteQPoch (-c * q) q n))) := tendsto_const_nhds
    convert hscaled.mul hconstant using 1 <;> (try rfl)
    · funext M
      unfold leftTerm homogeneousPoch
      ring
    · unfold leftTerm homogeneousPoch
      ring
  have hdominated : ∀ᶠ M : ℕ in atTop, ∀ n : ℕ,
      ‖leftTerm A (q ^ M) c q n‖ ≤ D * ‖thetaNatTerm z q n‖ := by
    exact Eventually.of_forall fun M n => by
      have hqM : ‖q ^ M‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hH := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_of_norm_a_le_one
        (q ^ M) A q hq hqM n
      have htheta :
          K ^ n * ‖q ^ RNotesQseries.triangular n‖ =
            ‖thetaNatTerm z q n‖ := by
        dsimp [z]
        simp only [thetaNatTerm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hK0, mul_pow,
          RNotesQseries.triangular,
          RNotes.forward_triangular_eq_choose_add, pow_add]
        ring
      rw [leftTerm_eq_coefficient, norm_mul, norm_mul]
      calc
        ‖homogeneousPoch A (q ^ M) q n‖ *
              ‖q ^ RNotesQseries.triangular n‖ *
              ‖Chapter01.Entry_1_3_2.denominatorCoefficient (-c) q n‖ ≤
            (K ^ n * ‖q ^ RNotesQseries.triangular n‖) * D := by
          gcongr
          · simpa [homogeneousPoch, K] using hH
          · exact hD n
        _ = D * ‖thetaNatTerm z q n‖ := by rw [htheta]; ring
  unfold leftSeries
  exact tendsto_tsum_of_dominated_convergence hmajor hpointwise hdominated

theorem rightSeries_b_qpow_tendsto
    (A c q : ℂ) (hq : chapterDomain q)
    (hc : DenominatorAdmissible c q) :
    Tendsto (fun M : ℕ => rightSeries A (q ^ M) c q) atTop
      (nhds (rightSeries A 0 c q)) := by
  have hpath : Chapter01.QGauss.DenominatorAdmissible (-q) q := fun n =>
    finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa) hq n
  obtain ⟨Db, hDb0, hDb⟩ :=
    Chapter01.QGauss.exists_shiftedDenominator_inv_norm_bound
      (-q) q hq hpath
  obtain ⟨Dq, hDq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq (eulerPochhammerInfinity_ne_zero q hq)
  have hc' : ∀ n, Upstream.finiteQPoch (-c * q) q n ≠ 0 := by
    simpa [DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hc
  have hcInf := qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-c * q) q hq hc'
  obtain ⟨Dc, hDc⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-c * q) q hq hcInf
  obtain ⟨CA, hCA⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound A q hq
  let B : ℝ := 1 + ‖A‖
  let C : ℝ := ‖c‖ + ‖A‖
  let K : ℝ := B * C
  let D : ℝ := CA * B * Dq * Db * Dc
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hK0 : 0 ≤ K := mul_nonneg hB0 hC0
  have hCA0 : 0 ≤ CA :=
    (norm_nonneg (Upstream.finiteQPoch A q 0)).trans (hCA 0)
  have hDq0 : 0 ≤ Dq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hDq 0)
  have hDc0 : 0 ≤ Dc :=
    (norm_nonneg (Upstream.finiteQPoch (-c * q) q 0)⁻¹).trans (hDc 0)
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let z : ℂ := (K : ℂ) * q ^ 2
  have hmajor : Summable (fun n : ℕ => D *
      ‖thetaNatTerm z (q ^ 3) n‖) :=
    (summable_thetaNatTerm z (q ^ 3) hq3).norm.mul_left D
  have hpointwise (n : ℕ) :
      Tendsto (fun M : ℕ => rightTerm A (q ^ M) c q n) atTop
        (nhds (rightTerm A 0 c q n)) := by
    have hHb := Chapter01.Entry_1_3_2.tendsto_scaledFinitePoch_a_qpow
      A q hq n
    have hdenb := tendsto_finiteQPoch_parameter_qpow (-q) q hq n
    have hnum : Tendsto (fun M : ℕ =>
        (-1 : ℂ) ^ n * Upstream.finiteQPoch A q n *
          Chapter01.Entry_1_3_2.scaledFinitePoch (q ^ M) A q n *
          homogeneousPoch A c q n * (1 - A * q ^ (2 * n)) *
          q ^ sourceExponent n) atTop
        (nhds ((-1 : ℂ) ^ n * Upstream.finiteQPoch A q n *
          Chapter01.Entry_1_3_2.scaledFinitePoch 0 A q n *
          homogeneousPoch A c q n * (1 - A * q ^ (2 * n)) *
          q ^ sourceExponent n)) := by
      exact (((((tendsto_const_nhds.mul tendsto_const_nhds).mul hHb).mul
        tendsto_const_nhds).mul tendsto_const_nhds).mul tendsto_const_nhds)
    have hden : Tendsto (fun M : ℕ =>
        Upstream.finiteQPoch q q n *
          Upstream.finiteQPoch (-(q ^ M) * q) q n *
          Upstream.finiteQPoch (-c * q) q n) atTop
        (nhds (Upstream.finiteQPoch q q n * 1 *
          Upstream.finiteQPoch (-c * q) q n)) := by
      convert (tendsto_const_nhds.mul hdenb).mul tendsto_const_nhds using 1 <;> (try rfl)
      funext M
      congr 3
      ring
    have hqden := finiteEulerPochhammer_ne_zero q hq n
    have hlimitden : Upstream.finiteQPoch q q n * 1 *
        Upstream.finiteQPoch (-c * q) q n ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero hqden one_ne_zero) (hc' n)
    first | exact hnum.div hden hlimitden
          | (have hsimpa_aux := hnum.div hden hlimitden; simp [rightTerm, homogeneousPoch] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hnum.div hden hlimitden; simp [rightTerm, homogeneousPoch] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta rightTerm; simpa [rightTerm, homogeneousPoch] using hnum.div hden hlimitden)
          | (delta homogeneousPoch; simpa [rightTerm, homogeneousPoch] using hnum.div hden hlimitden)
          | simpa [rightTerm, homogeneousPoch] using hnum.div hden hlimitden
  have hdominated : ∀ᶠ M : ℕ in atTop, ∀ n : ℕ,
      ‖rightTerm A (q ^ M) c q n‖ ≤
        D * ‖thetaNatTerm z (q ^ 3) n‖ := by
    exact Eventually.of_forall fun M n => by
      have hqM : ‖q ^ M‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hHb := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_of_norm_a_le_one
        (q ^ M) A q hq hqM n
      have hHc := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        c A q hq n
      have hcoefficient :
          ‖homogeneousPoch A (q ^ M) q n‖ *
              ‖homogeneousPoch A c q n‖ ≤ K ^ n := by
        calc
          _ ≤ B ^ n * C ^ n := by
            gcongr
            · simpa [homogeneousPoch, B] using hHb
            · simpa [homogeneousPoch, C, add_comm] using hHc
          _ = K ^ n := by dsimp [K]; rw [mul_pow]
      have hfactor : ‖1 - A * q ^ (2 * n)‖ ≤ B := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖A * q ^ (2 * n)‖ := norm_sub_le _ _
          _ ≤ 1 + ‖A‖ := by
            rw [norm_one, norm_mul, norm_pow]
            simpa [add_comm] using add_le_add_left
              (mul_le_of_le_one_right (norm_nonneg A)
                (pow_le_one₀ (norm_nonneg q) hq.le)) 1
          _ = B := rfl
      have htriple :
          ‖tripleDenominatorCoefficient (q ^ M) c q n‖ ≤ Dq * Db * Dc := by
        unfold tripleDenominatorCoefficient
        simp only [mul_inv_rev, norm_mul]
        have hbM :
            ‖(Upstream.finiteQPoch (-(q ^ M) * q) q n)⁻¹‖ ≤ Db := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hDb M n
        have hcb :
            ‖(Upstream.finiteQPoch (-c * q) q n)⁻¹‖ *
                ‖(Upstream.finiteQPoch (-(q ^ M) * q) q n)⁻¹‖ ≤
              Dc * Db :=
          mul_le_mul (hDc n) hbM (norm_nonneg _) (by positivity)
        have hcbq :
            ‖(Upstream.finiteQPoch (-c * q) q n)⁻¹‖ *
                  ‖(Upstream.finiteQPoch (-(q ^ M) * q) q n)⁻¹‖ *
                  ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤
                Dc * Db * Dq :=
          mul_le_mul hcb (hDq n) (norm_nonneg _) (by positivity)
        simpa [mul_comm, mul_left_comm, mul_assoc] using hcbq
      have htheta : K ^ n * ‖q ^ sourceExponent n‖ =
          ‖thetaNatTerm z (q ^ 3) n‖ := by
        have hz := congrArg norm (sourceWeight_eq_theta (K : ℂ) q n)
        simpa [z, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hK0] using hz
      rw [rightTerm_eq_coefficient]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
      have hP : ‖Upstream.finiteQPoch A q n‖ ≤ CA := hCA n
      have hfirst :
          ‖Upstream.finiteQPoch A q n‖ *
              ‖homogeneousPoch A (q ^ M) q n‖ *
              ‖homogeneousPoch A c q n‖ ≤ CA * K ^ n := by
        rw [mul_assoc]
        exact mul_le_mul hP hcoefficient (by positivity) hCA0
      have hfactorBound :
          ‖Upstream.finiteQPoch A q n‖ *
                ‖homogeneousPoch A (q ^ M) q n‖ *
                ‖homogeneousPoch A c q n‖ *
                ‖1 - A * q ^ (2 * n)‖ ≤ CA * K ^ n * B :=
        mul_le_mul hfirst hfactor (norm_nonneg _) (by positivity)
      have hweightBound :
          ‖Upstream.finiteQPoch A q n‖ *
                  ‖homogeneousPoch A (q ^ M) q n‖ *
                  ‖homogeneousPoch A c q n‖ *
                  ‖1 - A * q ^ (2 * n)‖ * ‖q ^ sourceExponent n‖ ≤
              CA * K ^ n * B * ‖q ^ sourceExponent n‖ :=
        mul_le_mul_of_nonneg_right hfactorBound (norm_nonneg _)
      have htotal :=
        mul_le_mul hweightBound htriple (norm_nonneg _) (by positivity)
      calc
        _ ≤ CA * K ^ n * B * ‖q ^ sourceExponent n‖ *
            (Dq * Db * Dc) := by simpa [mul_assoc] using htotal
        _ = D * ‖thetaNatTerm z (q ^ 3) n‖ := by
          rw [← htheta]
          dsimp [D]
          ring
  unfold rightSeries
  exact tendsto_tsum_of_dominated_convergence hmajor hpointwise hdominated

theorem prefactor_b_qpow_tendsto
    (A q : ℂ) (hq : chapterDomain q) :
    Tendsto (fun M : ℕ => prefactor A (q ^ M) q) atTop
      (nhds (prefactor A 0 q)) := by
  have hden := tendsto_qPochhammerInfinity_parameter_qpow (-q) q hq
  have hnum : Tendsto (fun _ : ℕ => qPochhammerInfinity A q) atTop
      (nhds (qPochhammerInfinity A q)) := tendsto_const_nhds
  have hfun : (fun M : ℕ => prefactor A (q ^ M) q) =
      fun M : ℕ => qPochhammerInfinity A q /
        qPochhammerInfinity (-q * q ^ M) q := by
    funext M
    unfold prefactor
    congr 2
    ring
  rw [hfun]
  first | exact hnum.div hden one_ne_zero
        | (have hsimpa_aux := hnum.div hden one_ne_zero; simp [prefactor, qPochhammerInfinity, qPochhammerFactor] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := hnum.div hden one_ne_zero; simp [prefactor, qPochhammerInfinity, qPochhammerFactor] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta prefactor; simpa [prefactor, qPochhammerInfinity, qPochhammerFactor] using hnum.div hden one_ne_zero)
        | (delta qPochhammerInfinity; simpa [prefactor, qPochhammerInfinity, qPochhammerFactor] using hnum.div hden one_ne_zero)
        | (delta qPochhammerFactor; simpa [prefactor, qPochhammerInfinity, qPochhammerFactor] using hnum.div hden one_ne_zero)
        | simpa [prefactor, qPochhammerInfinity, qPochhammerFactor] using hnum.div hden one_ne_zero

theorem statement_b_zero_of_c_nonzero
    (A c q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hc0 : c ≠ 0) (hc : DenominatorAdmissible c q) :
    statement A 0 c q := by
  have heq : ∀ M : ℕ,
      prefactor A (q ^ M) q * leftSeries A (q ^ M) c q =
        rightSeries A (q ^ M) c q := fun M =>
    statement_of_nonzero_parameters A (q ^ M) c q hq hq0
      (pow_ne_zero M hq0) hc0 (denominatorAdmissible_qpow q hq M) hc
  have hleft := (prefactor_b_qpow_tendsto A q hq).mul
    (leftSeries_b_qpow_tendsto A c q hq hc)
  have hright := rightSeries_b_qpow_tendsto A c q hq hc
  have heq' : ∀ᶠ M in atTop,
      rightSeries A (q ^ M) c q =
        prefactor A (q ^ M) q * leftSeries A (q ^ M) c q :=
    Eventually.of_forall fun M => (heq M).symm
  unfold statement
  exact tendsto_nhds_unique hleft (hright.congr' heq')

theorem statement_of_c_nonzero
    (A b c q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hc0 : c ≠ 0) (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q) :
    statement A b c q := by
  by_cases hb0 : b = 0
  · subst b
    exact statement_b_zero_of_c_nonzero A c q hq hq0 hc0 hc
  · exact statement_of_nonzero_parameters A b c q hq hq0 hb0 hc0 hb hc

theorem leftSeries_c_qpow_tendsto
    (A b q : ℂ) (hq : chapterDomain q) :
    Tendsto (fun M : ℕ => leftSeries A b (q ^ M) q) atTop
      (nhds (leftSeries A b 0 q)) := by
  have hpath : Chapter01.QGauss.DenominatorAdmissible (-q) q := fun n =>
    finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa) hq n
  obtain ⟨Dc, hDc0, hDc⟩ :=
    Chapter01.QGauss.exists_shiftedDenominator_inv_norm_bound
      (-q) q hq hpath
  obtain ⟨Dq, hDq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq (eulerPochhammerInfinity_ne_zero q hq)
  let K : ℝ := ‖b‖ + ‖A‖
  let D : ℝ := Dq * Dc
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hDq0 : 0 ≤ Dq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hDq 0)
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  let z : ℂ := (K : ℂ) * q
  have hmajor : Summable (fun n : ℕ => D * ‖thetaNatTerm z q n‖) :=
    (summable_thetaNatTerm z q hq).norm.mul_left D
  have hpointwise (n : ℕ) :
      Tendsto (fun M : ℕ => leftTerm A b (q ^ M) q n) atTop
        (nhds (leftTerm A b 0 q n)) := by
    have hden := tendsto_finiteQPoch_parameter_qpow (-q) q hq n
    have hnum : Tendsto (fun _ : ℕ =>
        homogeneousPoch A b q n *
          q ^ RNotesQseries.triangular n) atTop
        (nhds (homogeneousPoch A b q n *
          q ^ RNotesQseries.triangular n)) := tendsto_const_nhds
    have hqden := finiteEulerPochhammer_ne_zero q hq n
    have hdenfull : Tendsto (fun M : ℕ =>
        Upstream.finiteQPoch q q n *
          Upstream.finiteQPoch (-(q ^ M) * q) q n) atTop
        (nhds (Upstream.finiteQPoch q q n * 1)) := by
      have hden' : Tendsto (fun M : ℕ =>
          Upstream.finiteQPoch (-(q ^ M) * q) q n) atTop (nhds 1) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hden
      exact tendsto_const_nhds.mul hden'
    first | exact hnum.div hdenfull (mul_ne_zero hqden one_ne_zero)
          | (have hsimpa_aux := hnum.div hdenfull (mul_ne_zero hqden one_ne_zero); simp [leftTerm] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hnum.div hdenfull (mul_ne_zero hqden one_ne_zero); simp [leftTerm] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta leftTerm; simpa [leftTerm] using hnum.div hdenfull (mul_ne_zero hqden one_ne_zero))
          | simpa [leftTerm] using hnum.div hdenfull (mul_ne_zero hqden one_ne_zero)
  have hdominated : ∀ᶠ M : ℕ in atTop, ∀ n : ℕ,
      ‖leftTerm A b (q ^ M) q n‖ ≤ D * ‖thetaNatTerm z q n‖ := by
    exact Eventually.of_forall fun M n => by
      have hH := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        b A q hq n
      have hcM :
          ‖(Upstream.finiteQPoch (-(q ^ M) * q) q n)⁻¹‖ ≤ Dc := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hDc M n
      have htheta : K ^ n * ‖q ^ RNotesQseries.triangular n‖ =
          ‖thetaNatTerm z q n‖ := by
        dsimp [z]
        simp only [thetaNatTerm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hK0, mul_pow,
          RNotesQseries.triangular,
          RNotes.forward_triangular_eq_choose_add, pow_add]
        ring
      unfold leftTerm
      simp only [div_eq_mul_inv, mul_inv_rev, norm_mul]
      have hnumBound :
          ‖homogeneousPoch A b q n‖ *
              ‖q ^ RNotesQseries.triangular n‖ ≤
            K ^ n * ‖q ^ RNotesQseries.triangular n‖ :=
        mul_le_mul_of_nonneg_right
          (by simpa [homogeneousPoch, K] using hH) (norm_nonneg _)
      have hdenBound :
          ‖(Upstream.finiteQPoch (-(q ^ M) * q) q n)⁻¹‖ *
              ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤ Dc * Dq :=
        mul_le_mul hcM (hDq n) (norm_nonneg _) (by positivity)
      calc
        ‖homogeneousPoch A b q n‖ *
              ‖q ^ RNotesQseries.triangular n‖ *
              (‖(Upstream.finiteQPoch (-(q ^ M) * q) q n)⁻¹‖ *
                ‖(Upstream.finiteQPoch q q n)⁻¹‖) ≤
            (K ^ n * ‖q ^ RNotesQseries.triangular n‖) *
              (Dc * Dq) := by
          exact mul_le_mul hnumBound hdenBound (by positivity) (by positivity)
        _ = D * ‖thetaNatTerm z q n‖ := by
          rw [htheta]
          dsimp [D]
          ring
  unfold leftSeries
  exact tendsto_tsum_of_dominated_convergence hmajor hpointwise hdominated

theorem rightTerm_swap (A b c q : ℂ) (n : ℕ) :
    rightTerm A b c q n = rightTerm A c b q n := by
  unfold rightTerm
  ring

theorem rightSeries_swap (A b c q : ℂ) :
    rightSeries A b c q = rightSeries A c b q := by
  exact tsum_congr (rightTerm_swap A b c q)

theorem rightSeries_c_qpow_tendsto
    (A b q : ℂ) (hq : chapterDomain q)
    (hb : DenominatorAdmissible b q) :
    Tendsto (fun M : ℕ => rightSeries A b (q ^ M) q) atTop
      (nhds (rightSeries A b 0 q)) := by
  have h := rightSeries_b_qpow_tendsto A b q hq hb
  have hfun : (fun M : ℕ => rightSeries A b (q ^ M) q) =
      fun M : ℕ => rightSeries A (q ^ M) b q := by
    funext M
    exact rightSeries_swap A b (q ^ M) q
  rw [hfun]
  rw [rightSeries_swap A b 0 q]
  exact h

theorem statement_c_zero
    (A b q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hb : DenominatorAdmissible b q) :
    statement A b 0 q := by
  have heq : ∀ M : ℕ,
      prefactor A b q * leftSeries A b (q ^ M) q =
        rightSeries A b (q ^ M) q := fun M =>
    statement_of_c_nonzero A b (q ^ M) q hq hq0
      (pow_ne_zero M hq0) hb (denominatorAdmissible_qpow q hq M)
  have hleft := (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => prefactor A b q) atTop (nhds (prefactor A b q))).mul
    (leftSeries_c_qpow_tendsto A b q hq)
  have hright := rightSeries_c_qpow_tendsto A b q hq hb
  have heq' : ∀ᶠ M in atTop,
      rightSeries A b (q ^ M) q =
        prefactor A b q * leftSeries A b (q ^ M) q :=
    Eventually.of_forall fun M => (heq M).symm
  unfold statement
  exact tendsto_nhds_unique hleft (hright.congr' heq')

theorem statement_of_admissible_q_ne_zero
    (A b c q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q) :
    statement A b c q := by
  by_cases hc0 : c = 0
  · subst c
    exact statement_c_zero A b q hq hq0 hb
  · exact statement_of_c_nonzero A b c q hq hq0 hc0 hb hc

@[simp] theorem qPochhammerInfinity_zero_base (A : ℂ) :
    qPochhammerInfinity A 0 = 1 - A := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    A 0 (by norm_num) 1
  simpa [Upstream.finiteQPoch, qPochhammerInfinity,
    qPochhammerFactor] using hsplit

theorem leftTerm_q_zero_succ (A b c : ℂ) (n : ℕ) :
    leftTerm A b c 0 (n + 1) = 0 := by
  have htri : RNotesQseries.triangular (n + 1) ≠ 0 := by
    rw [RNotesQseries.triangular_succ]
    omega
  simp [leftTerm, htri]

theorem rightTerm_q_zero_succ (A b c : ℂ) (n : ℕ) :
    rightTerm A b c 0 (n + 1) = 0 := by
  have hexponent : sourceExponent (n + 1) ≠ 0 := by
    unfold sourceExponent RNotesQseries.triangular
    rw [RNotes.forward_triangular_eq_choose_add]
    omega
  simp [rightTerm, hexponent]

@[simp] theorem leftSeries_q_zero (A b c : ℂ) :
    leftSeries A b c 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm, homogeneousPoch,
      Chapter01.Entry_1_3_2.scaledFinitePoch]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ A b c n

@[simp] theorem rightSeries_q_zero (A b c : ℂ) :
    rightSeries A b c 0 = 1 - A := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm, homogeneousPoch,
      Chapter01.Entry_1_3_2.scaledFinitePoch, sourceExponent,
      RNotesQseries.triangular]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact rightTerm_q_zero_succ A b c n

@[simp] theorem prefactor_q_zero (A b : ℂ) :
    prefactor A b 0 = 1 - A := by
  simp [prefactor]

theorem statement_q_zero (A b c : ℂ) :
    statement A b c 0 := by
  simp [statement]

/-- Entry 4.2.3 on the homogeneous continuation of its full printed
parameter range, with the genuine source denominator poles excluded. -/
theorem statement_of_admissible
    (A b c q : ℂ) (hq : chapterDomain q)
    (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q) :
    statement A b c q := by
  by_cases hq0 : q = 0
  · subst q
    exact statement_q_zero A b c
  · exact statement_of_admissible_q_ne_zero A b c q hq hq0 hb hc

theorem identity (a b c q : ℂ) (hq : chapterDomain q)
    (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q) :
    sourceStatement a b c q := by
  exact statement_of_admissible (a * q) b c q hq hb hc

theorem sourceStatement_iff_literalStatement
    (a b c q : ℂ) (hb : b ≠ 0) (hc : c ≠ 0) :
    sourceStatement a b c q ↔ literalStatement (a * q) b c q := by
  exact statement_iff_literalStatement (a * q) b c q hb hc

theorem literalIdentity
    (a b c q : ℂ) (hq : chapterDomain q)
    (hb : DenominatorAdmissible b q)
    (hc : DenominatorAdmissible c q)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) :
    literalStatement (a * q) b c q := by
  exact (sourceStatement_iff_literalStatement a b c q hb0 hc0).mp
    (identity a b c q hq hb hc)

end

end RNotes.PartII.Chapter04.Entry_4_2_3


