-- Prove2me | Definitions.hex_8e.hex_a9.Def_RNotes_PartII_Chapter06_Entry_6_3_1_Coefficients
-- name    : RNotes_PartII_Chapter06_Entry_6_3_1_Coefficients
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T15:57:41.352866+00:00
-- url     : https://prove2.me/theorems/8ea9fad9-22f7-53d8-be2a-ae6ec4805fef
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_1_Coefficients
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_1_Coefficients` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_1_Coefficients of the rnote repository at 1c2af71d.

import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The coefficient recurrence behind Entry 6.3.1

After both finite lower q-Pochhammer factors are absorbed into their
infinite tails, expansion in the parameter `b` reduces Entry 6.3.1 to one
one-dimensional recurrence.  This file proves that recurrence without any
division by a q-power, so the endpoint `q = 0` is included.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_1_Coefficients

open RNotes
open Filter
open scoped Topology BigOperators

/-- The shifted `(-a*q;q)_infinity` tail remaining after a prefix of length
`n` has been absorbed. -/
noncomputable def shiftedTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity ((-a * q) * q ^ n) q

/-- Shift by one extracts exactly the next linear factor. -/
theorem shiftedTail_eq_factor_mul_succ (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    shiftedTail a q n =
      (1 + a * q ^ (n + 1)) * shiftedTail a q (n + 1) := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    ((-a * q) * q ^ n) q hq 1
  have hparameter : ((-a * q) * q ^ n) * q ^ 1 =
      (-a * q) * q ^ (n + 1) := by
    simp only [pow_succ]
    ring
  have hfactor : 1 - ((-a * q) * q ^ n) = 1 + a * q ^ (n + 1) := by
    rw [pow_succ]
    ring
  have hfinite : RNotes.Upstream.finiteQPoch ((-a * q) * q ^ n) q 1 =
      1 + a * q ^ (n + 1) := by
    simp [RNotes.Upstream.finiteQPoch]
    rw [pow_succ]
    ring
  rw [hparameter] at hsplit
  rw [hfinite] at hsplit
  simpa only [shiftedTail] using hsplit

/-- The shifted tails tend to one as the removed prefix grows. -/
theorem tendsto_shiftedTail_one (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (shiftedTail a q) atTop (𝓝 1) := by
  first | exact tendsto_qPochhammerInfinity_parameter_qpow (-a * q) q hq
        | (have hsimpa_aux := tendsto_qPochhammerInfinity_parameter_qpow (-a * q) q hq; simp only [shiftedTail] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := tendsto_qPochhammerInfinity_parameter_qpow (-a * q) q hq; simp only [shiftedTail] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta shiftedTail; simpa only [shiftedTail] using tendsto_qPochhammerInfinity_parameter_qpow (-a * q) q hq)
        | simpa only [shiftedTail] using tendsto_qPochhammerInfinity_parameter_qpow (-a * q) q hq

/-- The shifted tails are uniformly bounded in norm. -/
theorem exists_shiftedTail_norm_bound (a q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖shiftedTail a q n‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _
      (tendsto_shiftedTail_one a q hq)).exists_norm_le
  refine ⟨C, ?_, fun n => hC _ ⟨n, rfl⟩⟩
  exact (norm_nonneg (shiftedTail a q 0)).trans (hC _ ⟨0, rfl⟩)

/-- The geometric tail sum occurring in the coefficient of `b^m`. -/
noncomputable def geometricTailSum (a q : ℂ) (r : ℕ) : ℂ :=
  ∑' n : ℕ, q ^ (r * n) * shiftedTail a q n

/-- Every positive-power geometric tail is absolutely summable. -/
theorem geometricTailTerm_summable (a q : ℂ) (hq : ‖q‖ < 1)
    (r : ℕ) (hr : r ≠ 0) :
    Summable (fun n : ℕ => q ^ (r * n) * shiftedTail a q n) := by
  obtain ⟨C, hC0, hC⟩ := exists_shiftedTail_norm_bound a q hq
  have hbase : ‖q‖ ^ r < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq hr
  have hmajor : Summable (fun n : ℕ => C * (‖q‖ ^ r) ^ n) :=
    (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) r) hbase).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [norm_mul, norm_pow, ← pow_mul]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left (hC n)
      (pow_nonneg (norm_nonneg q) (r * n))

/-- The tail difference is the next geometric summand multiplied by `a`.
This is the local telescope used at the initial coefficient. -/
theorem shiftedTail_sub_succ (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    shiftedTail a q n - shiftedTail a q (n + 1) =
      a * (q ^ (n + 1) * shiftedTail a q (n + 1)) := by
  rw [shiftedTail_eq_factor_mul_succ a q hq n]
  ring

/-- The telescoping tail differences sum to the initial tail minus one. -/
theorem shiftedTail_difference_hasSum (a q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => shiftedTail a q n - shiftedTail a q (n + 1))
      (shiftedTail a q 0 - 1) := by
  have hgeom := geometricTailTerm_summable a q hq 1 (by norm_num)
  have hdiff :
      Summable (fun n : ℕ => shiftedTail a q n - shiftedTail a q (n + 1)) := by
    have hshift : Summable
        (fun n : ℕ => q ^ ((n + 1)) * shiftedTail a q (n + 1)) := by
      have hcomp : Summable
          (fun n : ℕ => q ^ (1 * (n + 1)) * shiftedTail a q (n + 1)) :=
        (summable_nat_add_iff 1).2 hgeom
      simpa using hcomp
    exact (hshift.mul_left a).congr
      (fun n => (shiftedTail_sub_succ a q hq n).symm)
  apply (hdiff.hasSum_iff_tendsto_nat).2
  have ht := tendsto_shiftedTail_one a q hq
  convert tendsto_const_nhds.sub ht using 1 <;> (try rfl)
  funext N
  have htel : (∑ n ∈ Finset.range N,
      (shiftedTail a q n - shiftedTail a q (n + 1))) =
      shiftedTail a q 0 - shiftedTail a q N := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  exact htel

/-- The first geometric coefficient is the elementary telescoping value. -/
theorem geometricTailSum_one (a q : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    geometricTailSum a q 1 =
      (-a⁻¹) + (1 + a⁻¹) * shiftedTail a q 0 := by
  have hgeom := geometricTailTerm_summable a q hq 1 (by norm_num)
  have hsplit := hgeom.sum_add_tsum_nat_add 1
  simp only [one_mul, Finset.sum_range_one, pow_zero, one_mul] at hsplit
  have hdiff := (shiftedTail_difference_hasSum a q hq).tsum_eq
  have htail :
      ∑' n : ℕ, q ^ (n + 1) * shiftedTail a q (n + 1) =
        (shiftedTail a q 0 - 1) / a := by
    apply (mul_left_cancel₀ ha)
    calc
      a * (∑' n : ℕ, q ^ (n + 1) * shiftedTail a q (n + 1)) =
          ∑' n : ℕ, a *
            (q ^ (n + 1) * shiftedTail a q (n + 1)) := by
        rw [tsum_mul_left]
      _ = ∑' n : ℕ,
          (shiftedTail a q n - shiftedTail a q (n + 1)) := by
        apply tsum_congr
        intro n
        exact (shiftedTail_sub_succ a q hq n).symm
      _ = shiftedTail a q 0 - 1 := hdiff
      _ = a * ((shiftedTail a q 0 - 1) / a) := by field_simp
  rw [geometricTailSum]
  simp only [one_mul]
  rw [← hsplit, htail]
  field_simp [ha]
  ring

/-- The recurrence before division by the finite Euler prefix. -/
theorem geometricTailSum_recurrence (a q : ℂ) (hq : ‖q‖ < 1)
    (m : ℕ) :
    a * geometricTailSum a q (m + 2) =
      (q ^ (m + 1) - 1) * geometricTailSum a q (m + 1) +
        (1 + a) * shiftedTail a q 0 := by
  let f : ℕ → ℂ := fun n => q ^ ((m + 1) * n) * shiftedTail a q n
  let g : ℕ → ℂ := fun n => q ^ ((m + 2) * n) * shiftedTail a q n
  have hf : Summable f :=
    geometricTailTerm_summable a q hq (m + 1) (by omega)
  have hg : Summable g :=
    geometricTailTerm_summable a q hq (m + 2) (by omega)
  have hfSplit := hf.sum_add_tsum_nat_add 1
  have hgSplit := hg.sum_add_tsum_nat_add 1
  have hweighted :
      ∑' n : ℕ, q ^ ((m + 1) * n) *
          (shiftedTail a q n - shiftedTail a q (n + 1)) =
        a * q * (∑' n : ℕ,
          q ^ ((m + 2) * n) * shiftedTail a q (n + 1)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [shiftedTail_sub_succ a q hq n]
    rw [pow_add]
    ring
  have hleft :
      ∑' n : ℕ, q ^ ((m + 1) * n) *
          (shiftedTail a q n - shiftedTail a q (n + 1)) =
        geometricTailSum a q (m + 1) -
          ∑' n : ℕ, q ^ ((m + 1) * n) * shiftedTail a q (n + 1) := by
    rw [geometricTailSum]
    have hsecond : Summable
        (fun n : ℕ => q ^ ((m + 1) * n) * shiftedTail a q (n + 1)) := by
      have hbound := exists_shiftedTail_norm_bound a q hq
      rcases hbound with ⟨C, hC0, hC⟩
      have hbase : ‖q‖ ^ (m + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg q) hq (by omega)
      have hmajor : Summable (fun n : ℕ => C * (‖q‖ ^ (m + 1)) ^ n) :=
        (summable_geometric_of_lt_one
          (pow_nonneg (norm_nonneg q) (m + 1)) hbase).mul_left C
      apply hmajor.of_norm_bounded
      intro n
      rw [norm_mul, norm_pow, ← pow_mul]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (hC (n + 1))
          (pow_nonneg (norm_nonneg q) ((m + 1) * n))
    calc
      (∑' n : ℕ, q ^ ((m + 1) * n) *
          (shiftedTail a q n - shiftedTail a q (n + 1))) =
          ∑' n : ℕ, (f n -
            q ^ ((m + 1) * n) * shiftedTail a q (n + 1)) := by
        apply tsum_congr
        intro n
        dsimp [f]
        ring
      _ = (∑' n : ℕ, f n) -
          ∑' n : ℕ, q ^ ((m + 1) * n) * shiftedTail a q (n + 1) :=
        hf.tsum_sub hsecond
      _ = geometricTailSum a q (m + 1) -
          ∑' n : ℕ, q ^ ((m + 1) * n) * shiftedTail a q (n + 1) := by
        rfl
  have hfShift :
      q ^ (m + 1) *
          (∑' n : ℕ, q ^ ((m + 1) * n) * shiftedTail a q (n + 1)) =
        geometricTailSum a q (m + 1) - shiftedTail a q 0 := by
    rw [geometricTailSum]
    calc
      q ^ (m + 1) *
          (∑' n : ℕ, q ^ ((m + 1) * n) * shiftedTail a q (n + 1)) =
        ∑' n : ℕ, q ^ (m + 1) *
          (q ^ ((m + 1) * n) * shiftedTail a q (n + 1)) := by
            rw [tsum_mul_left]
      _ = ∑' n : ℕ, f (n + 1) := by
        apply tsum_congr
        intro n
        dsimp [f]
        rw [Nat.mul_add, pow_add]
        ring
      _ = ∑' n : ℕ, f n - f 0 := by
        have := hfSplit
        simp only [Finset.sum_range_one] at this
        linear_combination this
      _ = geometricTailSum a q (m + 1) - shiftedTail a q 0 := by
        simp [f, geometricTailSum]
  have hgShift :
      q ^ (m + 2) *
          (∑' n : ℕ, q ^ ((m + 2) * n) * shiftedTail a q (n + 1)) =
        geometricTailSum a q (m + 2) - shiftedTail a q 0 := by
    rw [geometricTailSum]
    calc
      q ^ (m + 2) *
          (∑' n : ℕ, q ^ ((m + 2) * n) * shiftedTail a q (n + 1)) =
        ∑' n : ℕ, q ^ (m + 2) *
          (q ^ ((m + 2) * n) * shiftedTail a q (n + 1)) := by
            rw [tsum_mul_left]
      _ = ∑' n : ℕ, g (n + 1) := by
        apply tsum_congr
        intro n
        dsimp [g]
        rw [Nat.mul_add, pow_add]
        ring
      _ = ∑' n : ℕ, g n - g 0 := by
        have := hgSplit
        simp only [Finset.sum_range_one] at this
        linear_combination this
      _ = geometricTailSum a q (m + 2) - shiftedTail a q 0 := by
        simp [g, geometricTailSum]
  rw [hleft] at hweighted
  have hscaled := congrArg (fun z : ℂ => q ^ (m + 1) * z) hweighted
  change q ^ (m + 1) *
      (geometricTailSum a q (m + 1) -
        ∑' n : ℕ, q ^ ((m + 1) * n) * shiftedTail a q (n + 1)) =
    q ^ (m + 1) *
      (a * q * (∑' n : ℕ,
        q ^ ((m + 2) * n) * shiftedTail a q (n + 1))) at hscaled
  rw [mul_sub] at hscaled
  rw [hfShift] at hscaled
  have hqpow : q ^ (m + 1) * q = q ^ (m + 2) := by
    calc
      q ^ (m + 1) * q = q ^ ((m + 1) + 1) :=
        (pow_succ q (m + 1)).symm
      _ = q ^ (m + 2) := by rfl
  have hright :
      q ^ (m + 1) *
          (a * q * (∑' n : ℕ,
            q ^ ((m + 2) * n) * shiftedTail a q (n + 1))) =
        a * (q ^ (m + 2) *
          (∑' n : ℕ,
            q ^ ((m + 2) * n) * shiftedTail a q (n + 1))) := by
    rw [← hqpow]
    ring
  rw [hright, hgShift] at hscaled
  simp only [f, g] at hfSplit hgSplit
  linear_combination -hscaled

/-- The coefficient after division by `(q;q)_m`. -/
noncomputable def normalizedCoefficient (a q : ℂ) (m : ℕ) : ℂ :=
  geometricTailSum a q (m + 1) /
    RNotes.Upstream.finiteQPoch q q m

/-- The normalized coefficients satisfy an inhomogeneous first-order
recurrence. -/
theorem normalizedCoefficient_recurrence (a q : ℂ)
    (hq : ‖q‖ < 1) (ha : a ≠ 0) (m : ℕ) :
    normalizedCoefficient a q (m + 1) =
      (-a⁻¹) * normalizedCoefficient a q m +
        (1 + a⁻¹) * shiftedTail a q 0 /
          RNotes.Upstream.finiteQPoch q q (m + 1) := by
  have hrec := geometricTailSum_recurrence a q hq m
  have hEuler := finiteEulerPochhammer_ne_zero q hq m
  have hEulerSucc := finiteEulerPochhammer_ne_zero q hq (m + 1)
  have hsucc := RNotes.Upstream.finiteQPoch_succ q q m
  rw [normalizedCoefficient, normalizedCoefficient, hsucc]
  have hfactor : 1 - q * q ^ m = 1 - q ^ (m + 1) := by
    rw [pow_succ]
    ring
  have hfactor0 : 1 - q * q ^ m ≠ 0 := by
    intro hz
    have hz' : RNotes.Upstream.finiteQPoch q q (m + 1) = 0 := by
      rw [hsucc, hz, mul_zero]
    exact hEulerSucc hz'
  have hfactor0' : 1 - q ^ (m + 1) ≠ 0 := by
    rw [← hfactor]
    exact hfactor0
  rw [hfactor]
  rw [show m + 1 + 1 = m + 2 by omega]
  field_simp [ha, hEuler, hEulerSucc, hfactor0, hfactor0']
  linear_combination hrec

/-- The finite convolution appearing after antidiagonal regrouping of the
second partial-theta series. -/
noncomputable def finiteConvolution (a q : ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    (-1 : ℂ) ^ k * a⁻¹ ^ k /
      RNotes.Upstream.finiteQPoch q q (m - k)

/-- The explicit coefficient furnished by the two right-hand branches. -/
noncomputable def explicitCoefficient (a q : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (m + 1) * a⁻¹ ^ (m + 1) +
    (1 + a⁻¹) * shiftedTail a q 0 * finiteConvolution a q m

/-- The explicit convolution obeys the same recurrence as the normalized
tail coefficient. -/
theorem explicitCoefficient_recurrence (a q : ℂ) (m : ℕ) :
    explicitCoefficient a q (m + 1) =
      (-a⁻¹) * explicitCoefficient a q m +
        (1 + a⁻¹) * shiftedTail a q 0 /
          RNotes.Upstream.finiteQPoch q q (m + 1) := by
  have hconv :
      finiteConvolution a q (m + 1) =
        1 / RNotes.Upstream.finiteQPoch q q (m + 1) +
          (-a⁻¹) * finiteConvolution a q m := by
    rw [finiteConvolution, Finset.sum_range_succ']
    simp only [pow_zero, inv_pow, one_mul]
    rw [finiteConvolution]
    calc
      (∑ x ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ (x + 1) * (a ^ (x + 1))⁻¹ /
            RNotes.Upstream.finiteQPoch q q (m + 1 - (x + 1))) +
          1 / RNotes.Upstream.finiteQPoch q q (m + 1) =
        1 / RNotes.Upstream.finiteQPoch q q (m + 1) +
          ∑ x ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (x + 1) * (a ^ (x + 1))⁻¹ /
              RNotes.Upstream.finiteQPoch q q (m + 1 - (x + 1)) := by ring
      _ = 1 / RNotes.Upstream.finiteQPoch q q (m + 1) +
          (-a⁻¹) * ∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ k * a⁻¹ ^ k /
              RNotes.Upstream.finiteQPoch q q (m - k) := by
        rw [Finset.mul_sum]
        apply congrArg (fun z : ℂ =>
          1 / RNotes.Upstream.finiteQPoch q q (m + 1) + z)
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ m := by simpa using Finset.mem_range.mp hk
        rw [show m + 1 - (k + 1) = m - k by omega, pow_succ, pow_succ]
        simp only [inv_pow]
        ring
  rw [explicitCoefficient, explicitCoefficient, hconv]
  rw [pow_succ, pow_succ]
  ring

/-- Closed coefficient identity, valid also at `q=0`. -/
theorem normalizedCoefficient_eq_explicit (a q : ℂ)
    (hq : ‖q‖ < 1) (ha : a ≠ 0) (m : ℕ) :
    normalizedCoefficient a q m = explicitCoefficient a q m := by
  induction m with
  | zero =>
      rw [normalizedCoefficient, explicitCoefficient, finiteConvolution,
        geometricTailSum_one a q hq ha]
      simp
  | succ m ih =>
      rw [normalizedCoefficient_recurrence a q hq ha m,
        explicitCoefficient_recurrence a q m, ih]

end RNotes.PartII.Chapter06.Entry_6_3_1_Coefficients


