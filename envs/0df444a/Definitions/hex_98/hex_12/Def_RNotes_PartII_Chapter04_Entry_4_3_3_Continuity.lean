-- Prove2me | Definitions.hex_98.hex_12.Def_RNotes_PartII_Chapter04_Entry_4_3_3_Continuity
-- name    : RNotes_PartII_Chapter04_Entry_4_3_3_Continuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:20:05.788495+00:00
-- url     : https://prove2.me/theorems/98121d4c-83cd-5183-89ff-218f73f9ab97
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_3_Continuity
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_3_Continuity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_3_Continuity of the rnote repository at ff7e780a.

import Definitions.hex_c1.hex_fd.Def_RNotes_PartII_Chapter04_Entry_4_3_3_Limit
import Definitions.hex_68.hex_76.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Continuity
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Sequences

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.3: continuity removal of the proof-only all-step locus

This file removes only the temporary base-`q` denominator exclusions used by
`Entry_4_3_3_Limit`.  It does not extend the source quotient series across
the genuine even `a`-poles.  Instead it clears exactly that genuine finite
product family, proves normal convergence of the two cleared series, passes
the all-step identity through a dense sequence, and cancels the clearing
factor only at an `AEvenAdmissible` target.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_3

open RNotes
open Filter Topology

noncomputable section

/-! ## Clear only the genuine even `a` denominator -/

noncomputable def aClearedLeftTerm
    (a b q : ℂ) (n : ℕ) : ℂ :=
  reducedBNumerator b q n *
    a ^ n * q ^ RNotesQseries.triangular n *
    aEvenTail a q n *
    (reducedBDenominator b q n)⁻¹

/-- Left series after multiplication by the genuine even `a` product. -/
noncomputable def aClearedLeftSeries
    (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, aClearedLeftTerm a b q n

/-- Right summand after multiplication by the shifted even `a` tail. -/
noncomputable def aClearedRightTerm
    (a b q : ℂ) (n : ℕ) : ℂ :=
  entry433RightCore a b q n * aEvenTail a q n

/-- Right series after multiplication by the genuine even `a` product. -/
noncomputable def aClearedRightSeries
    (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, aClearedRightTerm a b q n

/-! ## Reuse the Entry 4.2.16 shifted-product package -/

theorem aEvenTail_eq_denominatorTail
    (a q : ℂ) (n : ℕ) :
    aEvenTail a q n =
      Entry_4_2_16.denominatorTail a (q ^ 2) n := by
  unfold aEvenTail Entry_4_2_16.denominatorTail
  congr 1
  rw [(pow_mul q 2 n).symm,
    show 2 * n + 2 = 2 + 2 * n by omega,
    pow_add]
  ring

/-- Each shifted even `a` tail varies continuously with the source parameter;
this is the pointwise input for normal convergence of the cleared series. -/
theorem continuous_aEvenTail_parameter
    (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Continuous (fun a : ℂ => aEvenTail a q n) := by
  have hq2 := norm_sq_lt_one_specialization q hq
  simpa only [aEvenTail_eq_denominatorTail] using
    (Entry_4_2_16.continuous_denominatorTail_parameter
      (q ^ 2) hq2 n)

/-- Shifted even `a` tails are uniformly bounded on every closed parameter
disk, independently of their starting index. -/
theorem exists_aEvenTail_norm_bound
    (q : ℂ) (hq : ‖q‖ < 1) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : ℂ, ‖a‖ ≤ R →
        ∀ n : ℕ, ‖aEvenTail a q n‖ ≤ C := by
  have hq2 := norm_sq_lt_one_specialization q hq
  obtain ⟨C, hC0, hC⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      (q ^ 2) hq2 R hR
  refine ⟨C, hC0, ?_⟩
  intro a ha n
  simpa only [aEvenTail_eq_denominatorTail] using hC a ha n

/-- The complete even clearing product is continuous in `a`. -/
theorem continuous_aEvenProduct_parameter
    (q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => aEvenProduct a q) := by
  simpa [aEvenProduct, aEvenTail] using
    (continuous_aEvenTail_parameter q hq 0)

/-- Genuine even-prefix admissibility makes the complete even clearing
product nonzero, so it may be cancelled at the final target parameter. -/
theorem aEvenProduct_ne_zero
    (a q : ℂ) (hq : ‖q‖ < 1)
    (ha : AEvenAdmissible a q) :
    aEvenProduct a q ≠ 0 := by
  unfold aEvenProduct
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-a * q ^ 2) (q ^ 2)
    (norm_sq_lt_one_specialization q hq) ha

/-! ## Uniform fixed-`b` estimates -/

theorem exists_bEvenPrefix_inv_norm_bound
    (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : BEvenAdmissible b q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ,
        ‖(Upstream.finiteQPoch
            (-b * q ^ 2) (q ^ 2) n)⁻¹‖ ≤ C := by
  have hq2 := norm_sq_lt_one_specialization q hq
  have hInf :
      qPochhammerInfinity (-b * q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-b * q ^ 2) (q ^ 2) hq2 hb
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-b * q ^ 2) (q ^ 2) hq2 hInf
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      ((Upstream.finiteQPoch
        (-b * q ^ 2) (q ^ 2) 0)⁻¹)).trans (hC 0)
  exact ⟨C, hC0, hC⟩

/-- Coarse exponential growth of the moving reduced `b` numerator. -/
theorem norm_reducedBNumerator_le
    (b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖reducedBNumerator b q n‖ ≤ (1 + ‖b‖) ^ n := by
  have hq2 := norm_sq_lt_one_specialization q hq
  have hqpow :
      ‖q ^ (n + 1 + n % 2)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hraw :=
    Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
      (-b) (q ^ 2) (q ^ (n + 1 + n % 2)) 1
      hq2 (by norm_num) hqpow (n / 2)
  have hparam :
      q ^ (n + 1 + n % 2) * (-b) =
        -b * q ^ (n + 1 + n % 2) := by
    ring
  unfold reducedBNumerator
  rw [← hparam]
  calc
    _ ≤ (1 + (1 : ℝ) * ‖(-b : ℂ)‖) ^ (n / 2) := hraw
    _ = (1 + ‖b‖) ^ (n / 2) := by simp
    _ ≤ (1 + ‖b‖) ^ n := by
      exact pow_le_pow_right₀
        (by linarith [norm_nonneg b]) (Nat.div_le_self n 2)

/-! ## Exact cancellation against the global genuine product -/

theorem aEvenProduct_mul_leftTerm
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (ha : AEvenAdmissible a q) (n : ℕ) :
    aEvenProduct a q * leftTerm a b q n =
      aClearedLeftTerm a b q n := by
  rw [aEvenProduct_split a q hq n]
  unfold leftTerm aClearedLeftTerm
  simp only [div_eq_mul_inv, mul_inv_rev]
  have hcancel :
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹ = 1 :=
    mul_inv_cancel₀ (ha n)
  calc
    _ = reducedBNumerator b q n *
          a ^ n * q ^ RNotesQseries.triangular n *
          aEvenTail a q n *
          (reducedBDenominator b q n)⁻¹ *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
            (Upstream.finiteQPoch
              (-a * q ^ 2) (q ^ 2) n)⁻¹) := by
        ring
      _ = _ := by rw [hcancel]; ring

/-- Multiplying the corrected right summand by the complete even product
replaces its finite denominator with the shifted even tail. -/
theorem aEvenProduct_mul_rightTerm
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (ha : AEvenAdmissible a q) (n : ℕ) :
    aEvenProduct a q * rightTerm a b q n =
      aClearedRightTerm a b q n := by
  rw [aEvenProduct_split a q hq n]
  unfold rightTerm aClearedRightTerm entry433RightCore
  simp only [div_eq_mul_inv, mul_inv_rev]
  have hcancel :
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹ = 1 :=
    mul_inv_cancel₀ (ha n)
  calc
    _ = ((-1 : ℂ) ^ n *
          H433 a b q n *
          Upstream.finiteQPoch q (q ^ 2) n *
          (1 + a * q ^ (4 * n + 1)) *
          a ^ (2 * n) * q ^ (4 * n ^ 2 + n) *
          (Upstream.finiteQPoch
            (-b * q ^ 2) (q ^ 2) n)⁻¹ *
          aEvenTail a q n) *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
            (Upstream.finiteQPoch
              (-a * q ^ 2) (q ^ 2) n)⁻¹) := by
        ring
    _ = _ := by rw [hcancel]; ring

/-- The complete even product converts the corrected left series to its
globally continuous cleared series. -/
theorem aEvenProduct_mul_leftSeries
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (ha : AEvenAdmissible a q) :
    aEvenProduct a q * leftSeries a b q =
      aClearedLeftSeries a b q := by
  unfold leftSeries aClearedLeftSeries
  rw [← tsum_mul_left]
  exact tsum_congr fun n =>
    aEvenProduct_mul_leftTerm a b q hq ha n

/-- The complete even product converts the corrected right series to its
globally continuous cleared series. -/
theorem aEvenProduct_mul_rightSeries
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (ha : AEvenAdmissible a q) :
    aEvenProduct a q * rightSeries a b q =
      aClearedRightSeries a b q := by
  unfold rightSeries aClearedRightSeries
  rw [← tsum_mul_left]
  exact tsum_congr fun n =>
    aEvenProduct_mul_rightTerm a b q hq ha n

/-! ## Normal convergence of the cleared left series -/

theorem continuous_aClearedLeftSeries_parameter
    (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : BEvenAdmissible b q) :
    Continuous (fun a : ℂ => aClearedLeftSeries a b q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let B : ℝ := 1 + ‖b‖
  let K : ℝ := B * R
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Ca, hCa0, hCa⟩ :=
    exists_aEvenTail_norm_bound q hq R hR0
  obtain ⟨Cb, hCb0, hCb⟩ :=
    exists_bEvenPrefix_inv_norm_bound b q hq hb
  have hCbRed :
      ∀ n : ℕ,
        ‖(reducedBDenominator b q n)⁻¹‖ ≤ Cb := by
    intro n
    simpa [reducedBDenominator] using hCb (n / 2)
  let D : ℝ := Ca * Cb
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  let z : ℂ := (K : ℂ) * q
  have hmajor :
      Summable (fun n : ℕ => D * ‖thetaNatTerm z q n‖) :=
    (summable_thetaNatTerm z q hq).norm.mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, aClearedLeftTerm x b q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      exact ((((continuous_const.mul (continuous_id.pow n)).mul
        continuous_const).mul
        (continuous_aEvenTail_parameter q hq n)).mul
        continuous_const).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hnum := norm_reducedBNumerator_le b q hq n
      have hxpow : ‖x‖ ^ n ≤ R ^ n :=
        pow_le_pow_left₀ (norm_nonneg x) hxR n
      have hcore :
          ‖reducedBNumerator b q n‖ * ‖x‖ ^ n ≤ K ^ n := by
        calc
          _ ≤ B ^ n * R ^ n :=
            mul_le_mul hnum hxpow (by positivity) (by positivity)
          _ = K ^ n := by
            dsimp [B, K]
            rw [mul_pow]
      have htheta :
          K ^ n * ‖q‖ ^ RNotesQseries.triangular n =
            ‖thetaNatTerm z q n‖ := by
        dsimp [z]
        simp only [thetaNatTerm, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hK0, mul_pow,
          RNotesQseries.triangular,
          RNotes.forward_triangular_eq_choose_add, pow_add]
        ring
      have h1 :
          (‖reducedBNumerator b q n‖ * ‖x‖ ^ n) *
              ‖q‖ ^ RNotesQseries.triangular n ≤
            K ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
        mul_le_mul_of_nonneg_right hcore (by positivity)
      have h2 :
          ((‖reducedBNumerator b q n‖ * ‖x‖ ^ n) *
              ‖q‖ ^ RNotesQseries.triangular n) *
              ‖aEvenTail x q n‖ ≤
            (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * Ca :=
        mul_le_mul h1 (hCa x hxR n) (norm_nonneg _) (by positivity)
      have h3 :
          (((‖reducedBNumerator b q n‖ * ‖x‖ ^ n) *
              ‖q‖ ^ RNotesQseries.triangular n) *
              ‖aEvenTail x q n‖) *
              ‖(reducedBDenominator b q n)⁻¹‖ ≤
            ((K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * Ca) * Cb :=
        mul_le_mul h2 (hCbRed n) (norm_nonneg _) (by positivity)
      unfold aClearedLeftTerm
      simp only [norm_mul, norm_pow]
      calc
        _ = (((‖reducedBNumerator b q n‖ * ‖x‖ ^ n) *
              ‖q‖ ^ RNotesQseries.triangular n) *
              ‖aEvenTail x q n‖) *
              ‖(reducedBDenominator b q n)⁻¹‖ := by ring
        _ ≤ ((K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * Ca) * Cb := h3
        _ = D * ‖thetaNatTerm z q n‖ := by
          rw [← htheta]
          dsimp [D]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [aClearedLeftSeries] using
    hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

/-! ## Normal convergence of the cleared right series -/

theorem continuous_aClearedRightSeries_parameter
    (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : BEvenAdmissible b q) :
    Continuous (fun a : ℂ => aClearedRightSeries a b q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let Bh : ℝ := ‖b‖ + R * ‖q‖
  let K : ℝ := Bh * R ^ 2
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hBh0 : 0 ≤ Bh := by dsimp [Bh]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hq2 := norm_sq_lt_one_specialization q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      q (q ^ 2) hq2
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans
      (hCq 0)
  obtain ⟨Cb, hCb0, hCb⟩ :=
    exists_bEvenPrefix_inv_norm_bound b q hq hb
  obtain ⟨Ca, hCa0, hCa⟩ :=
    exists_aEvenTail_norm_bound q hq R hR0
  let D : ℝ := (1 + R) * Cq * Cb * Ca
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor :
      Summable (fun n : ℕ =>
        D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, aClearedRightTerm x b q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      have hH : Continuous (fun x : ℂ => H433 x b q n) := by
        unfold H433 Chapter01.Entry_1_3_2.scaledFinitePoch
        fun_prop
      have hlin :
          Continuous (fun x : ℂ => 1 + x * q ^ (4 * n + 1)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      unfold aClearedRightTerm entry433RightCore
      exact (((((((continuous_const.mul hH).mul continuous_const).mul
        hlin).mul (continuous_id.pow (2 * n))).mul
        continuous_const).mul continuous_const).mul
        (continuous_aEvenTail_parameter q hq n)).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hxq : ‖x * q‖ ≤ R * ‖q‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hxR (norm_nonneg q)
      have hbase : ‖b‖ + ‖x * q‖ ≤ Bh := by
        dsimp [Bh]
        linarith
      have hH : ‖H433 x b q n‖ ≤ Bh ^ n :=
        (norm_H433_le x b q hq n).trans
          (pow_le_pow_left₀ (by positivity) hbase n)
      have hxpow : ‖x‖ ^ (2 * n) ≤ (R ^ 2) ^ n := by
        calc
          _ ≤ R ^ (2 * n) :=
            pow_le_pow_left₀ (norm_nonneg x) hxR (2 * n)
          _ = (R ^ 2) ^ n := by rw [pow_mul]
      have hcore :
          ‖H433 x b q n‖ * ‖x‖ ^ (2 * n) ≤ K ^ n := by
        calc
          _ ≤ Bh ^ n * (R ^ 2) ^ n :=
            mul_le_mul hH hxpow (by positivity) (by positivity)
          _ = K ^ n := by
            dsimp [K]
            rw [mul_pow]
      have hqdecay :
          ‖q‖ ^ (4 * n ^ 2 + n) ≤ ‖q‖ ^ (n ^ 2) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      have hqpow : ‖q‖ ^ (4 * n + 1) ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      have hxqpow :
          ‖x‖ * ‖q‖ ^ (4 * n + 1) ≤ R := by
        calc
          _ ≤ R * 1 :=
            mul_le_mul hxR hqpow (by positivity) (by positivity)
          _ = R := by ring
      have hfactor :
          ‖1 + x * q ^ (4 * n + 1)‖ ≤ 1 + R := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖x * q ^ (4 * n + 1)‖ :=
            norm_add_le _ _
          _ = 1 + ‖x‖ * ‖q‖ ^ (4 * n + 1) := by
            rw [norm_one, norm_mul, norm_pow]
          _ ≤ 1 + R := by
            simpa [add_comm] using add_le_add_left hxqpow 1
      have h1 :
          (‖H433 x b q n‖ * ‖x‖ ^ (2 * n)) *
              ‖q‖ ^ (4 * n ^ 2 + n) ≤
            K ^ n * ‖q‖ ^ (n ^ 2) :=
        mul_le_mul hcore hqdecay (by positivity) (by positivity)
      have h2 :
          ((‖H433 x b q n‖ * ‖x‖ ^ (2 * n)) *
              ‖q‖ ^ (4 * n ^ 2 + n)) *
              ‖Upstream.finiteQPoch q (q ^ 2) n‖ ≤
            (K ^ n * ‖q‖ ^ (n ^ 2)) * Cq :=
        mul_le_mul h1 (hCq n) (norm_nonneg _) (by positivity)
      have h3 :
          (((‖H433 x b q n‖ * ‖x‖ ^ (2 * n)) *
              ‖q‖ ^ (4 * n ^ 2 + n)) *
              ‖Upstream.finiteQPoch q (q ^ 2) n‖) *
              ‖1 + x * q ^ (4 * n + 1)‖ ≤
            ((K ^ n * ‖q‖ ^ (n ^ 2)) * Cq) * (1 + R) :=
        mul_le_mul h2 hfactor (norm_nonneg _) (by positivity)
      have h4 :
          ((((‖H433 x b q n‖ * ‖x‖ ^ (2 * n)) *
              ‖q‖ ^ (4 * n ^ 2 + n)) *
              ‖Upstream.finiteQPoch q (q ^ 2) n‖) *
              ‖1 + x * q ^ (4 * n + 1)‖) *
              ‖(Upstream.finiteQPoch
                (-b * q ^ 2) (q ^ 2) n)⁻¹‖ ≤
            (((K ^ n * ‖q‖ ^ (n ^ 2)) * Cq) *
              (1 + R)) * Cb :=
        mul_le_mul h3 (hCb n) (norm_nonneg _) (by positivity)
      have h5 :
          (((((‖H433 x b q n‖ * ‖x‖ ^ (2 * n)) *
              ‖q‖ ^ (4 * n ^ 2 + n)) *
              ‖Upstream.finiteQPoch q (q ^ 2) n‖) *
              ‖1 + x * q ^ (4 * n + 1)‖) *
              ‖(Upstream.finiteQPoch
                (-b * q ^ 2) (q ^ 2) n)⁻¹‖) *
              ‖aEvenTail x q n‖ ≤
            ((((K ^ n * ‖q‖ ^ (n ^ 2)) * Cq) *
              (1 + R)) * Cb) * Ca :=
        mul_le_mul h4 (hCa x hxR n) (norm_nonneg _) (by positivity)
      unfold aClearedRightTerm entry433RightCore
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
      calc
        _ = (((((‖H433 x b q n‖ * ‖x‖ ^ (2 * n)) *
              ‖q‖ ^ (4 * n ^ 2 + n)) *
              ‖Upstream.finiteQPoch q (q ^ 2) n‖) *
              ‖1 + x * q ^ (4 * n + 1)‖) *
              ‖(Upstream.finiteQPoch
                (-b * q ^ 2) (q ^ 2) n)⁻¹‖) *
              ‖aEvenTail x q n‖ := by ring
        _ ≤ ((((K ^ n * ‖q‖ ^ (n ^ 2)) * Cq) *
              (1 + R)) * Cb) * Ca := h5
        _ = D * (K ^ n * ‖q‖ ^ (n ^ 2)) := by
          dsimp [D]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [aClearedRightSeries] using
    hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

/-! ## Countable proof-only all-step exceptional set -/

/-- For `q ≠ 0`, these are exactly the possible parameter values at which a
factor `1 + a*q^(m+2)` vanishes.  The `q = 0` case is handled separately. -/
def entry433AllStepExceptional (q : ℂ) : Set ℂ :=
  Set.range (fun m : ℕ => -(q ^ (m + 2))⁻¹)

/-- The proof-only all-step exceptional parameter set is countable. -/
theorem entry433AllStepExceptional_countable (q : ℂ) :
    (entry433AllStepExceptional q).Countable :=
  Set.countable_range _

/-- The complement of the proof-only exceptional set is dense. -/
theorem entry433AllStepRegular_dense (q : ℂ) :
    Dense (entry433AllStepExceptional q)ᶜ :=
  (entry433AllStepExceptional_countable q).dense_compl ℂ

/-- Outside the explicit exceptional set, every temporary base-`q` `a`
prefix required by the limiting Bailey proof is nonzero. -/
theorem entry433AllStepRegular_of_not_mem
    (a q : ℂ) (hq0 : q ≠ 0)
    (ha : a ∉ entry433AllStepExceptional q) :
    ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 2) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro m
  change 1 - (-a * q ^ 2) * q ^ m ≠ 0
  intro hzero
  have hprod : (-a * q ^ 2) * q ^ m = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hmul : a * q ^ (m + 2) = -1 := by
    calc
      a * q ^ (m + 2) = -((-a * q ^ 2) * q ^ m) := by
        rw [show m + 2 = 2 + m by omega, pow_add]
        ring
      _ = -1 := by rw [hprod]
  have hqpow : q ^ (m + 2) ≠ 0 := pow_ne_zero _ hq0
  have hvalue : a = -(q ^ (m + 2))⁻¹ := by
    field_simp [hqpow]
    exact hmul
  apply ha
  exact ⟨m, hvalue.symm⟩

/-- Every target parameter is approached by a sequence satisfying all
temporary base-`q` prefix conditions. -/
theorem exists_entry433AllStep_approximation
    (a q : ℂ) (hq0 : q ≠ 0) :
    ∃ u : ℕ → ℂ,
      Tendsto u atTop (𝓝 a) ∧
      ∀ j n : ℕ,
        Upstream.finiteQPoch (-u j * q ^ 2) q n ≠ 0 := by
  have hclosure :
      a ∈ closure (entry433AllStepExceptional q)ᶜ := by
    rw [(entry433AllStepRegular_dense q).closure_eq]
    exact Set.mem_univ a
  obtain ⟨u, huMem, huLim⟩ :=
    mem_closure_iff_seq_limit.mp hclosure
  refine ⟨u, huLim, ?_⟩
  intro j
  exact entry433AllStepRegular_of_not_mem
    (u j) q hq0 (huMem j)

/-! ## Remove the proof-only all-step restriction -/

/-- Entry 4.3.3 on the genuine corrected domain.  The density argument
removes only the proof-only all-step regularity requirement. -/
theorem entry433_identity
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haEven : AEvenAdmissible a q)
    (hbEven : BEvenAdmissible b q) :
    leftSeries a b q = rightSeries a b q := by
  have hQ :
      ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0 := by
    intro n
    exact RNotes.finiteEulerPochhammer_ne_zero q hq n
  by_cases hq0 : q = 0
  · subst q
    have haAll0 :
        ∀ n : ℕ,
          Upstream.finiteQPoch
            (-a * (0 : ℂ) ^ 2) 0 n ≠ 0 := by
      intro n
      simpa using hQ n
    exact entry433_identity_allStep
      a b 0 (by norm_num) haAll0 hbEven
      (fun N =>
        entry433_bailey_relation
          a b 0 N hQ haAll0 hbEven)
  · obtain ⟨u, huLim, huAll⟩ :=
      exists_entry433AllStep_approximation a q hq0
    have hclearedSeq :
        ∀ j : ℕ,
          aClearedLeftSeries (u j) b q =
            aClearedRightSeries (u j) b q := by
      intro j
      have huEven : AEvenAdmissible (u j) q := by
        intro n
        exact aEvenPrefix_ne_zero_of_allStep
          (u j) q (huAll j) n
      have hid :
          leftSeries (u j) b q = rightSeries (u j) b q :=
        entry433_identity_allStep
          (u j) b q hq (huAll j) hbEven
          (fun N =>
            entry433_bailey_relation
              (u j) b q N hQ (huAll j) hbEven)
      calc
        aClearedLeftSeries (u j) b q =
            aEvenProduct (u j) q * leftSeries (u j) b q :=
          (aEvenProduct_mul_leftSeries
            (u j) b q hq huEven).symm
        _ = aEvenProduct (u j) q * rightSeries (u j) b q := by
          rw [hid]
        _ = aClearedRightSeries (u j) b q :=
          aEvenProduct_mul_rightSeries
            (u j) b q hq huEven
    have hL :
        Tendsto (fun j : ℕ => aClearedLeftSeries (u j) b q)
          atTop (𝓝 (aClearedLeftSeries a b q)) :=
      (continuous_aClearedLeftSeries_parameter
        b q hq hbEven).continuousAt.tendsto.comp huLim
    have hR :
        Tendsto (fun j : ℕ => aClearedRightSeries (u j) b q)
          atTop (𝓝 (aClearedRightSeries a b q)) :=
      (continuous_aClearedRightSeries_parameter
        b q hq hbEven).continuousAt.tendsto.comp huLim
    have hR' :
        Tendsto (fun j : ℕ => aClearedLeftSeries (u j) b q)
          atTop (𝓝 (aClearedRightSeries a b q)) := by
      have heq :
          (fun j : ℕ => aClearedLeftSeries (u j) b q) =
            (fun j : ℕ => aClearedRightSeries (u j) b q) := by
        funext j
        exact hclearedSeq j
      rw [heq]
      exact hR
    have hcleared :
        aClearedLeftSeries a b q =
          aClearedRightSeries a b q :=
      tendsto_nhds_unique hL hR'
    have hprod : aEvenProduct a q ≠ 0 :=
      aEvenProduct_ne_zero a q hq haEven
    apply mul_left_cancel₀ hprod
    calc
      aEvenProduct a q * leftSeries a b q =
          aClearedLeftSeries a b q :=
        aEvenProduct_mul_leftSeries a b q hq haEven
      _ = aClearedRightSeries a b q := hcleared
      _ = aEvenProduct a q * rightSeries a b q :=
        (aEvenProduct_mul_rightSeries a b q hq haEven).symm

/-! ## Literal printed-right bridge, deliberately separate -/

/-- Literal presentation of the printed right summand.  The only removable
presentation restored here is `(a*q/b;q²)_n*b^n`; consequently `b ≠ 0`
appears only in the bridge below, never in `entry433_identity`. -/
noncomputable def literalRightTerm433
    (a b q : ℂ) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n *
      (Upstream.finiteQPoch (a * q / b) (q ^ 2) n * b ^ n) *
      Upstream.finiteQPoch q (q ^ 2) n *
      (1 + a * q ^ (4 * n + 1)) *
      a ^ (2 * n) * q ^ (4 * n ^ 2 + n)) /
    (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)

/-- Infinite series in the source's literal reciprocal-parameter
presentation. -/
noncomputable def literalRightSeries433
    (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm433 a b q n

/-- On `b ≠ 0`, the printed reciprocal block equals its homogeneous
continuation term by term. -/
theorem literalRightTerm433_eq_rightTerm
    (a b q : ℂ) (hb0 : b ≠ 0) (n : ℕ) :
    literalRightTerm433 a b q n = rightTerm a b q n := by
  unfold literalRightTerm433 rightTerm
  rw [literalPoch_mul_pow_eq_H433 a b q hb0 n]

/-- On `b ≠ 0`, the literal printed right series equals the corrected
homogeneous right series. -/
theorem literalRightSeries433_eq_rightSeries
    (a b q : ℂ) (hb0 : b ≠ 0) :
    literalRightSeries433 a b q = rightSeries a b q := by
  unfold literalRightSeries433 rightSeries
  exact tsum_congr fun n =>
    literalRightTerm433_eq_rightTerm a b q hb0 n

/-- The literal bridge is intentionally downstream of the homogeneous
corrected theorem, so `b = 0` remains available in `entry433_identity`. -/
theorem entry433_literal_identity
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haEven : AEvenAdmissible a q)
    (hbEven : BEvenAdmissible b q)
    (hb0 : b ≠ 0) :
    leftSeries a b q = literalRightSeries433 a b q := by
  calc
    leftSeries a b q = rightSeries a b q :=
      entry433_identity a b q hq haEven hbEven
    _ = literalRightSeries433 a b q :=
      (literalRightSeries433_eq_rightSeries a b q hb0).symm

end

end RNotes.PartII.Chapter04.Entry_4_3_3


