-- Prove2me | solution 1 for Auto.aux_reductionBracket_positive_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:50:20.620662+00:00
-- url     : https://prove2.me/submissions/bb998172-6c67-4e0d-a23d-19e2584da8ad

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_fc.hex_af.Thm_Auto_aux_reductionNKernel_caseOne_cancellation
public import Theorems.hex_53.hex_70.Thm_Auto_aux_reduction_orientation_one_alpha_zero
public import Theorems.hex_0c.hex_6b.Thm_Auto_aux_reduction_orientation_one_alpha_one
public import Theorems.hex_4d.hex_37.Thm_Auto_aux_reduction_orientation_zero_total_integral_bound
public import Theorems.hex_6f.hex_5b.Thm_Auto_aux_reduction_orientation_one_total_integrable
public import Theorems.hex_82.hex_70.Thm_Auto_aux_reduction_orientation_one_alpha_zero_integrable
public import Theorems.hex_c2.hex_3b.Thm_Auto_aux_reduction_orientation_one_alpha_one_integrable
public import Theorems.hex_92.hex_29.Thm_Auto_aux_reduction_orientation_zero_total_integrable
public import Theorems.hex_b5.hex_f9.Thm_Auto_aux_reduction_Crho_nonneg
public import Theorems.hex_8e.hex_16.Thm_Auto_aux_reduction_occurrence_zero_pointwise
public import Theorems.hex_88.hex_7d.Thm_Auto_aux_reduction_occurrence_one_pointwise
public import Theorems.hex_0d.hex_3b.Thm_Auto_aux_reduction_finite_integral_bridge
public import Theorems.hex_81.hex_1b.Thm_Auto_aux_reductionBracket_positive_slots_u0
public import Theorems.hex_79.hex_e3.Thm_Auto_aux_reductionBracket_positive_slots_u1

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (hh : 1 ≤ h) (j : ℤ) (v : RealPlane) :
    |reductionNKernel n D h j v| ≤
      C_increaseDataBracketDomination * Real.rpow 2 (-(h : ℝ) / 3) *
        ∑ q ∈ D.triples, ∑ slot : Fin 8,
          aux_reductionBracketTerm D h (q, slot) j v := by
  classical
  let w0 : ℝ := (v.1 + v.2) / 2
  let w1 : ℝ := (v.2 - v.1) / 2
  have hv : v = (w0 - w1, w0 + w1) := by
    rcases v with ⟨v0, v1⟩
    ext <;> dsimp [w0, w1] <;> ring
  rw [hv, aux_reductionNKernel_caseOne_cancellation hn D h j w0 w1]
  let lam : ℝ := (2 : ℝ) ^ h * D.a j
  let r : ℝ := Real.rpow 2 (-((h : ℝ) / 3))
  let c : ℝ := C_rhoKernelsReduction * (2 * r)
  let P : ReductionScaleTriple D.a → ℝ → ℝ := fun q p =>
    if q.orientation = 0 then
      (scaledBracketBumpReal (7 / 6 : ℝ) lam w0 +
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)
    else
      (scaledBracketBumpReal (7 / 6 : ℝ) lam w0 +
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1)
  let H : ℝ → ℝ := fun p =>
    |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
      |D.kernel j (-w1 - p, w1 - p)|
  let T : ℝ := ∑ q ∈ D.triples, ∑ slot : Fin 8,
    aux_reductionBracketTerm D h (q, slot) j (w0 - w1, w0 + w1)
  have hbase : 0 < D.a j := (D.a_spaced j).1
  have hlam : 0 < lam := by
    dsimp [lam]
    exact mul_pos (by positivity) hbase
  have hr : 0 ≤ r := by
    dsimp [r]
    positivity
  have hC : 0 ≤ C_rhoKernelsReduction := aux_reduction_Crho_nonneg
  have hc : 0 ≤ c := mul_nonneg hC (mul_nonneg (by norm_num) hr)
  have hscaleLeft (q : ReductionScaleTriple D.a) : q.left j ≤ lam := by
    calc
      q.left j ≤ D.a j := q.left_le_base j
      _ ≤ (2 : ℝ) ^ h * D.a j := by
        have hp : 1 ≤ (2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right hp hbase.le]
  have hscaleRight (q : ReductionScaleTriple D.a) : q.right j ≤ lam := by
    calc
      q.right j ≤ D.a j := q.right_le_base j
      _ ≤ (2 : ℝ) ^ h * D.a j := by
        have hp : 1 ≤ (2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right hp hbase.le]
  have hPint (q : ReductionScaleTriple D.a) (_hq : q ∈ D.triples) : Integrable (P q) := by
    have ht0 : 0 < q.left j := q.left_spaced j |>.1
    have ht1 : 0 < q.right j := q.right_spaced j |>.1
    by_cases hu : q.orientation = 0
    · simpa [P, hu] using
        aux_reduction_orientation_zero_total_integrable w0 w1 lam (q.left j) (q.right j)
          hlam ht0 ht1
    · simpa [P, hu] using
        aux_reduction_orientation_one_total_integrable w0 w1 lam (q.left j) (q.right j)
          hlam ht0 ht1
  have hHnon (p : ℝ) : 0 ≤ H p := by
    dsimp [H]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hocc (q : ReductionScaleTriple D.a) (hq : q ∈ D.triples) (p : ℝ) :
      |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
        (scaledBracketBumpReal (3 / 2 : ℝ) (q.left j)
            ((W q.orientation (-w1 - p, w1 - p)).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) (q.right j)
            ((W q.orientation (-w1 - p, w1 - p)).2)) ≤
        c * P q p := by
    by_cases hu : q.orientation = 0
    · simpa [c, P, lam, r, hu] using
        aux_reduction_occurrence_zero_pointwise hn D h hh q j w0 w1 p hu
    · have hu1 : q.orientation = 1 := by
        omega
      simpa [c, P, lam, r, hu] using
        aux_reduction_occurrence_one_pointwise hn D h hh q j w0 w1 p hu1
  have hbound (p : ℝ) : H p ≤ c * ∑ q ∈ D.triples, P q p := by
    have hdecay := D.kernel_decay j (-w1 - p, w1 - p)
    have hmul := mul_le_mul_of_nonneg_left hdecay
      (abs_nonneg (rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0))
    dsimp [H]
    calc
      |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
          |D.kernel j (-w1 - p, w1 - p)| ≤
          |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
            ∑ q ∈ D.triples,
              scaledBracketBumpReal (3 / 2 : ℝ) (q.left j)
                ((W q.orientation (-w1 - p, w1 - p)).1) *
              scaledBracketBumpReal (3 / 2 : ℝ) (q.right j)
                ((W q.orientation (-w1 - p, w1 - p)).2) := hmul
      _ = ∑ q ∈ D.triples,
          |rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0| *
            (scaledBracketBumpReal (3 / 2 : ℝ) (q.left j)
                ((W q.orientation (-w1 - p, w1 - p)).1) *
              scaledBracketBumpReal (3 / 2 : ℝ) (q.right j)
                ((W q.orientation (-w1 - p, w1 - p)).2)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ q ∈ D.triples, c * P q p := by
          apply Finset.sum_le_sum
          intro q hq
          exact hocc q hq p
      _ = c * ∑ q ∈ D.triples, P q p := (Finset.mul_sum _ _ _).symm
  have hbridge := aux_reduction_finite_integral_bridge D.triples c
    (fun _ : ℝ => 1) H P hc (fun _ => by norm_num) hHnon hbound
    (fun q hq => by simpa using hPint q hq)
  have hmain : (∫ p : ℝ, H p) ≤ c * ∑ q ∈ D.triples, ∫ p : ℝ, P q p := by
    simpa using hbridge
  have hslot (q : ReductionScaleTriple D.a) (hq : q ∈ D.triples) :
      (∫ p : ℝ, P q p) ≤ (2 : ℝ) ^ (9 : ℕ) *
        ∑ slot : Fin 8,
          aux_reductionBracketTerm D h (q, slot) j (w0 - w1, w0 + w1) := by
    have ht0 : 0 < q.left j := q.left_spaced j |>.1
    have ht1 : 0 < q.right j := q.right_spaced j |>.1
    have hh0 : h ≠ 0 := Nat.ne_of_gt hh
    by_cases hu : q.orientation = 0
    · have hI := aux_reduction_orientation_zero_total_integral_bound w0 w1 lam
        (q.left j) (q.right j) hlam ht0 ht1 (hscaleLeft q) (hscaleRight q)
      have hactive := aux_reductionBracket_positive_slots_u0 D h q j w0 w1 hh0 hu
      calc
        (∫ p : ℝ, P q p) ≤ (2 : ℝ) ^ (9 : ℕ) *
            (scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
                scaledBracketBumpReal (7 / 6 : ℝ) (max (q.left j) (q.right j))
                  (Real.sqrt 2 * w1) +
              scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 - w1) *
                scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w0 + w1) +
              scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w0 - w1) *
                scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + w1) +
              scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
                scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
              scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
                scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * w1)) := by
          simpa [P, hu] using hI
        _ ≤ (2 : ℝ) ^ (9 : ℕ) *
            ∑ slot : Fin 8,
              aux_reductionBracketTerm D h (q, slot) j (w0 - w1, w0 + w1) :=
          mul_le_mul_of_nonneg_left (by simpa [lam, aux_reductionBracketLambda] using hactive)
            (by positivity)
    · have hu1 : q.orientation = 1 := by
        omega
      let S : ℝ :=
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1)
      have h0int := aux_reduction_orientation_one_alpha_zero_integrable w0 w1 lam
        (q.left j) (q.right j) hlam ht0 ht1
      have h1int := aux_reduction_orientation_one_alpha_one_integrable w0 w1 lam
        (q.left j) (q.right j) hlam ht0 ht1
      have hI0 := aux_reduction_orientation_one_alpha_zero w0 w1 lam
        (q.left j) (q.right j) hlam ht0 ht1
      have hI1 := aux_reduction_orientation_one_alpha_one w0 w1 lam
        (q.left j) (q.right j) hlam ht0 ht1 (hscaleLeft q)
      have hactive := aux_reductionBracket_positive_slots_u1 D h q j w0 w1 hh0 hu1
      rw [show P q = (fun p : ℝ =>
        scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1)) by
          funext p
          simp [P, hu]
          ring]
      rw [integral_add h0int h1int]
      calc
        (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
              scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1)) +
          ∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) lam (w0 + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
              scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) ≤
            (2 : ℝ) ^ (9 : ℕ) * S + (2 : ℝ) ^ (9 : ℕ) * S := by
              simpa only [S, mul_assoc] using add_le_add hI0 hI1
        _ = (2 : ℝ) ^ (9 : ℕ) * (S + S) := by ring
        _ ≤ (2 : ℝ) ^ (9 : ℕ) *
            ∑ slot : Fin 8,
              aux_reductionBracketTerm D h (q, slot) j (w0 - w1, w0 + w1) :=
          mul_le_mul_of_nonneg_left (by simpa [S, lam, aux_reductionBracketLambda] using hactive)
            (by positivity)
  have hsum : (∑ q ∈ D.triples, ∫ p : ℝ, P q p) ≤ (2 : ℝ) ^ (9 : ℕ) * T := by
    calc
      (∑ q ∈ D.triples, ∫ p : ℝ, P q p) ≤
          ∑ q ∈ D.triples, (2 : ℝ) ^ (9 : ℕ) *
            ∑ slot : Fin 8,
              aux_reductionBracketTerm D h (q, slot) j (w0 - w1, w0 + w1) := by
        apply Finset.sum_le_sum
        intro q hq
        exact hslot q hq
      _ = (2 : ℝ) ^ (9 : ℕ) * T := by
        dsimp [T]
        rw [Finset.mul_sum]
  calc
    |∫ p : ℝ, (rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0) *
        D.kernel j (-w1 - p, w1 - p)| ≤
        ∫ p : ℝ, |(rhoKernel n D.a h j (w0 + p) - rhoKernel n D.a h j w0) *
          D.kernel j (-w1 - p, w1 - p)| := abs_integral_le_integral_abs
    _ = ∫ p : ℝ, H p := by
      apply integral_congr_ae
      filter_upwards [] with p
      simp [H, abs_mul]
    _ ≤ c * ∑ q ∈ D.triples, ∫ p : ℝ, P q p := hmain
    _ ≤ c * ((2 : ℝ) ^ (9 : ℕ) * T) := mul_le_mul_of_nonneg_left hsum hc
    _ = C_increaseDataBracketDomination * r * T := by
      dsimp [c]
      rw [C_increaseDataBracketDomination]
      norm_num
      ring
    _ = C_increaseDataBracketDomination * Real.rpow 2 (-(h : ℝ) / 3) *
        ∑ q ∈ D.triples, ∑ slot : Fin 8,
          aux_reductionBracketTerm D h (q, slot) j (w0 - w1, w0 + w1) := by
      dsimp [r, T]
      have hneg : -(h : ℝ) / 3 = -((h : ℝ) / 3) := by ring
      rw [hneg]
end Auto
