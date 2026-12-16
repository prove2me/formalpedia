-- Prove2me | Definitions.hex_45.hex_14.Def_RNotes_PartII_Chapter04_Entry_4_3_7_Limit
-- name    : RNotes_PartII_Chapter04_Entry_4_3_7_Limit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:25:25.350621+00:00
-- url     : https://prove2.me/theorems/45147b61-8e9b-56aa-a2ed-620dffe9dbe0
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_7_Limit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_7_Limit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_7_Limit of the rnote repository at ff7e780a.

import Definitions.hex_5f.hex_82.Def_RNotes_PartII_Chapter04_Entry_4_3_7_Recurrence

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.7: vanishing of the iterated remainder

The homogeneous q-difference equation is closed by one normal-convergence
bound on the full parameter orbit `(a*q^N, b*q^(2*N))`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_7

open RNotes Filter Topology
open scoped BigOperators

noncomputable section

open RNotes.PartII.Chapter04.Entry_4_3_5

theorem orbit_parameter_norm_le
    (x q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ‖x * q ^ N‖ ≤ ‖x‖ := by
  rw [norm_mul, norm_pow]
  have hp : ‖q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  nlinarith [norm_nonneg x]

private theorem clearedLeftTerm_orbit_norm_le
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (Ct Cq : ℝ)
    (hCt : ∀ (x : ℂ), ‖x‖ ≤ ‖a‖ → ∀ n : ℕ,
      ‖Entry_4_2_16.denominatorTail x q n‖ ≤ Ct)
    (hCq : ∀ n : ℕ,
      ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ Cq)
    (N n : ℕ) :
    ‖clearedLeftTerm (a * q ^ N) (b * q ^ (2 * N)) q n‖ ≤
      (Ct * Ct * Cq) *
        ((‖b‖ + ‖-(a ^ 2 * q ^ 2)‖) ^ n * ‖q ^ (n ^ 2)‖) := by
  let x : ℂ := a * q ^ N
  let y : ℂ := b * q ^ (2 * N)
  let K : ℝ := ‖b‖ + ‖-(a ^ 2 * q ^ 2)‖
  have hx : ‖x‖ ≤ ‖a‖ := orbit_parameter_norm_le a q hq N
  have hy : ‖y‖ ≤ ‖b‖ := orbit_parameter_norm_le b q hq (2 * N)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hx2 : ‖x ^ 2‖ ≤ ‖a‖ ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hparam : ‖y‖ + ‖-(x ^ 2 * q ^ 2)‖ ≤ K := by
    calc
      _ = ‖y‖ + ‖x ^ 2‖ * ‖q ^ 2‖ := by simp
      _ ≤ ‖b‖ + ‖a‖ ^ 2 * ‖q ^ 2‖ := by
        gcongr
      _ = K := by
        dsimp [K]
        simp only [norm_neg, norm_mul, norm_pow]
  have hH0 := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
    y (-(x ^ 2 * q ^ 2)) (q ^ 2) hq2 n
  have hH : ‖H435 x y q n‖ ≤ K ^ n := by
    unfold H435
    exact hH0.trans (pow_le_pow_left₀ (by positivity) hparam n)
  have hpos : ‖aPositiveInfinity x q‖ ≤ Ct := by
    rw [aPositiveInfinity_eq_denominatorTail]
    exact hCt (-x) (by simpa using hx) 0
  have hneg : ‖aNegativeEvenTail x q n‖ ≤ Ct := by
    rw [aNegativeEvenTail_eq_denominatorTail]
    exact hCt x hx (2 * n)
  have hweight : ‖q ^ (n * (n + 1))‖ ≤ ‖q ^ (n ^ 2)‖ := by
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hCt0 : 0 ≤ Ct :=
    (norm_nonneg (Entry_4_2_16.denominatorTail 0 q 0)).trans
      (hCt 0 (by simp) 0)
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hCq 0)
  have h1 :
      (1 * ‖H435 x y q n‖) * ‖q‖ ^ (n * (n + 1)) ≤
        K ^ n * ‖q‖ ^ (n ^ 2) :=
    mul_le_mul (by simpa using hH) (by simpa [norm_pow] using hweight)
      (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hpos (norm_nonneg (aPositiveInfinity x q))
    (by positivity)
  have h3 := mul_le_mul h2 hneg (norm_nonneg (aNegativeEvenTail x q n))
    (by positivity)
  have h4 := mul_le_mul h3 (hCq n)
    (norm_nonneg ((Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹))
    (by positivity)
  change ‖clearedLeftTerm x y q n‖ ≤ _
  unfold clearedLeftTerm
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  convert h4 using 1 <;> (try rfl)
  dsimp [K]
  simp only [norm_neg, norm_mul, norm_pow]
  ring

private theorem clearedRightTerm_orbit_norm_le
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (Cb Cq : ℝ)
    (hCb : ∀ (x : ℂ), ‖x‖ ≤ ‖b‖ → ∀ n : ℕ,
      ‖Entry_4_2_16.denominatorTail x (q ^ 2) n‖ ≤ Cb)
    (hCq : ∀ n : ℕ, ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤ Cq)
    (N n : ℕ) :
    ‖clearedRightTerm (a * q ^ N) (b * q ^ (2 * N)) q n‖ ≤
      ((1 + ‖a‖ ^ 2) * Cb * Cq) *
        (((1 + ‖a‖ * ‖q‖) *
          (‖b‖ + ‖-(a ^ 2 * q ^ 2)‖) * ‖a‖) ^ n *
            ‖q ^ (n ^ 2)‖) := by
  let x : ℂ := a * q ^ N
  let y : ℂ := b * q ^ (2 * N)
  let P : ℝ := 1 + ‖a‖ * ‖q‖
  let B : ℝ := ‖b‖ + ‖-(a ^ 2 * q ^ 2)‖
  let K : ℝ := P * B * ‖a‖
  have hx : ‖x‖ ≤ ‖a‖ := orbit_parameter_norm_le a q hq N
  have hy : ‖y‖ ≤ ‖b‖ := orbit_parameter_norm_le b q hq (2 * N)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hfinite := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
    q q x ‖a‖ hq (norm_nonneg a) hx n
  have hfinite' : ‖Upstream.finiteQPoch (x * q) q n‖ ≤ P ^ n := by
    simpa [P] using hfinite
  have hx2 : ‖x ^ 2‖ ≤ ‖a‖ ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hparam : ‖y‖ + ‖-(x ^ 2 * q ^ 2)‖ ≤ B := by
    calc
      _ = ‖y‖ + ‖x ^ 2‖ * ‖q ^ 2‖ := by simp
      _ ≤ ‖b‖ + ‖a‖ ^ 2 * ‖q ^ 2‖ := by gcongr
      _ = B := by
        dsimp [B]
        simp only [norm_neg, norm_mul, norm_pow]
  have hH0 := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
    y (-(x ^ 2 * q ^ 2)) (q ^ 2) hq2 n
  have hH : ‖H435 x y q n‖ ≤ B ^ n := by
    unfold H435
    exact hH0.trans (pow_le_pow_left₀ (by positivity) hparam n)
  have hfactor : ‖1 - x ^ 2 * q ^ (4 * n + 2)‖ ≤ 1 + ‖a‖ ^ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖x ^ 2 * q ^ (4 * n + 2)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖a‖ ^ 2 := by
        simp only [norm_one, norm_mul, norm_pow]
        have hp : ‖q‖ ^ (4 * n + 2) ≤ 1 :=
          pow_le_one₀ (norm_nonneg q) hq.le
        calc
          1 + ‖x‖ ^ 2 * ‖q‖ ^ (4 * n + 2) ≤
              1 + ‖a‖ ^ 2 * 1 := by gcongr
          _ = 1 + ‖a‖ ^ 2 := by ring
  have hxpow : ‖x‖ ^ n ≤ ‖a‖ ^ n :=
    pow_le_pow_left₀ (norm_nonneg x) hx n
  have hcoef :
      ‖Upstream.finiteQPoch (x * q) q n‖ * ‖H435 x y q n‖ *
          ‖x‖ ^ n ≤ K ^ n := by
    calc
      _ ≤ P ^ n * B ^ n * ‖a‖ ^ n := by gcongr
      _ = K ^ n := by dsimp [K]; rw [mul_pow, mul_pow]
  have hexp : n ^ 2 ≤ n * (5 * n + 1) / 2 := by
    rw [sourceExponent437_eq]
    omega
  have hweight :
      ‖q ^ (n * (5 * n + 1) / 2)‖ ≤ ‖q ^ (n ^ 2)‖ := by
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  have htail : ‖bTail y q n‖ ≤ Cb := by
    rw [bTail_eq_denominatorTail]
    exact hCb (-y) (by simpa using hy) n
  have hK0 : 0 ≤ K := by dsimp [K, P, B]; positivity
  have hCb0 : 0 ≤ Cb :=
    (norm_nonneg (Entry_4_2_16.denominatorTail 0 (q ^ 2) 0)).trans
      (hCb 0 (by simp) 0)
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  have h1 := mul_le_mul hcoef hfactor (norm_nonneg _)
    (by positivity)
  have h2 := mul_le_mul h1 (by simpa [norm_pow] using hweight)
    (by positivity) (by positivity)
  have h3 := mul_le_mul h2 htail (norm_nonneg _) (by positivity)
  have h4 := mul_le_mul h3 (hCq n)
    (norm_nonneg ((Upstream.finiteQPoch q q n)⁻¹)) (by positivity)
  change ‖clearedRightTerm x y q n‖ ≤ _
  unfold clearedRightTerm
  simp only [div_eq_mul_inv, norm_mul, norm_pow]
  convert h4 using 1 <;> (try rfl)
  · ring
  · dsimp [K, P, B]
    ring

/-- Both corrected series, hence their difference, stay bounded on the
parameter orbit used by the recurrence. -/
theorem exists_clearedDefect_orbit_norm_bound
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, ∀ N : ℕ,
      ‖clearedDefect (a * q ^ N) (b * q ^ (2 * N)) q‖ ≤ C := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Ct, hCt0, hCt⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      q hq ‖a‖ (norm_nonneg a)
  obtain ⟨Cb, hCb0, hCb⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      (q ^ 2) hq2 ‖b‖ (norm_nonneg b)
  have hEuler2 : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq2, hCq2⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler2
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hEuler
  let KL : ℝ := ‖b‖ + ‖-(a ^ 2 * q ^ 2)‖
  let KR : ℝ := (1 + ‖a‖ * ‖q‖) * KL * ‖a‖
  let ML : ℕ → ℝ := fun n =>
    (Ct * Ct * Cq2) * (KL ^ n * ‖q ^ (n ^ 2)‖)
  let MR : ℕ → ℝ := fun n =>
    ((1 + ‖a‖ ^ 2) * Cb * Cq) * (KR ^ n * ‖q ^ (n ^ 2)‖)
  have hKL0 : 0 ≤ KL := by dsimp [KL]; positivity
  have hKR0 : 0 ≤ KR := by dsimp [KR, KL]; positivity
  have hML : Summable ML :=
    (Entry_4_2_1.summable_pow_mul_square KL q hKL0 hq).mul_left
      (Ct * Ct * Cq2)
  have hMR : Summable MR :=
    (Entry_4_2_1.summable_pow_mul_square KR q hKR0 hq).mul_left
      ((1 + ‖a‖ ^ 2) * Cb * Cq)
  refine ⟨(∑' n : ℕ, ML n) + ∑' n : ℕ, MR n, ?_⟩
  intro N
  have hLs := clearedLeftTerm_summable
    (a * q ^ N) (b * q ^ (2 * N)) q hq
  have hRs := clearedRightTerm_summable
    (a * q ^ N) (b * q ^ (2 * N)) q hq
  have hLle :
      (∑' n : ℕ, ‖clearedLeftTerm (a * q ^ N) (b * q ^ (2 * N)) q n‖) ≤
        ∑' n : ℕ, ML n :=
    hLs.norm.tsum_le_tsum
      (clearedLeftTerm_orbit_norm_le a b q hq Ct Cq2 hCt hCq2 N) hML
  have hRle :
      (∑' n : ℕ, ‖clearedRightTerm (a * q ^ N) (b * q ^ (2 * N)) q n‖) ≤
        ∑' n : ℕ, MR n :=
    hRs.norm.tsum_le_tsum
      (clearedRightTerm_orbit_norm_le a b q hq Cb Cq hCb hCq N) hMR
  unfold clearedDefect clearedLeftSeries clearedRightSeries
  calc
    ‖(∑' n : ℕ, clearedLeftTerm (a * q ^ N) (b * q ^ (2 * N)) q n) -
        ∑' n : ℕ, clearedRightTerm (a * q ^ N) (b * q ^ (2 * N)) q n‖ ≤
      ‖∑' n : ℕ, clearedLeftTerm (a * q ^ N) (b * q ^ (2 * N)) q n‖ +
        ‖∑' n : ℕ, clearedRightTerm (a * q ^ N) (b * q ^ (2 * N)) q n‖ :=
      norm_sub_le _ _
    _ ≤ (∑' n : ℕ, ‖clearedLeftTerm (a * q ^ N) (b * q ^ (2 * N)) q n‖) +
        ∑' n : ℕ, ‖clearedRightTerm (a * q ^ N) (b * q ^ (2 * N)) q n‖ :=
      add_le_add (norm_tsum_le_tsum_norm hLs.norm)
        (norm_tsum_le_tsum_norm hRs.norm)
    _ ≤ (∑' n : ℕ, ML n) + ∑' n : ℕ, MR n := add_le_add hLle hRle

/-! ## Finite iteration and uniqueness -/

/-- Closed product of the first `N` recurrence coefficients. -/
noncomputable def recurrenceMultiplier (a q : ℂ) (N : ℕ) : ℂ :=
  a ^ N * q ^ RNotesQseries.triangular N *
    Upstream.finiteQPoch (a * q) q N

theorem clearedDefect_iterate
    (a b q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    clearedDefect a b q =
      recurrenceMultiplier a q N *
        clearedDefect (a * q ^ N) (b * q ^ (2 * N)) q := by
  induction N with
  | zero => simp [recurrenceMultiplier]
  | succ N ih =>
      rw [ih, clearedDefect_qdifference _ _ _ hq]
      unfold recurrenceMultiplier
      rw [Upstream.finiteQPoch_succ,
        RNotesQseries.triangular_succ, pow_succ, pow_add]
      have haShift : (a * q ^ N) * q = a * q ^ (N + 1) := by
        rw [pow_succ']
        ring
      have hbShift : (b * q ^ (2 * N)) * q ^ 2 =
          b * q ^ (2 * (N + 1)) := by
        rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add]
        ring
      have hbShift' : (b * q ^ (2 * N)) * (q ^ 1 * q) =
          b * q ^ (2 * (N + 1)) := by
        simpa [pow_one, pow_two] using hbShift
      rw [haShift, hbShift']
      simp only [Nat.succ_eq_add_one, pow_succ']
      ring

theorem recurrenceMultiplier_tendsto_zero
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (recurrenceMultiplier a q) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a * q) q hq
  have hC0 : 0 ≤ C :=
    (norm_nonneg (Upstream.finiteQPoch (a * q) q 0)).trans (hC 0)
  have hbase := Chapter01.EntirePochSeries.summable_pow_mul_triangular
    ‖a‖ q (norm_nonneg a) hq
  have hbase' : Summable (fun N : ℕ =>
      ‖a‖ ^ N * ‖q‖ ^ RNotesQseries.triangular N) := by
    simpa only [norm_pow] using hbase
  apply squeeze_zero_norm (a := fun N : ℕ =>
    C * (‖a‖ ^ N * ‖q‖ ^ RNotesQseries.triangular N))
  · intro N
    unfold recurrenceMultiplier
    simp only [norm_mul, norm_pow]
    calc
      ‖a‖ ^ N * ‖q‖ ^ RNotesQseries.triangular N *
          ‖Upstream.finiteQPoch (a * q) q N‖ ≤
        (‖a‖ ^ N * ‖q‖ ^ RNotesQseries.triangular N) * C :=
        mul_le_mul_of_nonneg_left (hC N) (by positivity)
      _ = C * (‖a‖ ^ N *
          ‖q‖ ^ RNotesQseries.triangular N) := by ring
  · convert tendsto_const_nhds.mul hbase'.tendsto_atTop_zero using 1 <;> (try rfl) <;> simp

/-- Corrected denominator-cleared Entry 4.3.7 on the full Chapter 4 disk. -/
theorem entry437_cleared_identity
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    clearedStatement a b q := by
  obtain ⟨C, hC⟩ := exists_clearedDefect_orbit_norm_bound a b q hq
  have hC0 : 0 ≤ C :=
    (norm_nonneg (clearedDefect a b q)).trans (by simpa using hC 0)
  have hmult := recurrenceMultiplier_tendsto_zero a q hq
  have hproduct : Tendsto
      (fun N : ℕ => recurrenceMultiplier a q N *
        clearedDefect (a * q ^ N) (b * q ^ (2 * N)) q)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun N : ℕ =>
      C * ‖recurrenceMultiplier a q N‖)
    · intro N
      rw [norm_mul]
      calc
        ‖recurrenceMultiplier a q N‖ *
            ‖clearedDefect (a * q ^ N) (b * q ^ (2 * N)) q‖ ≤
          ‖recurrenceMultiplier a q N‖ * C :=
        mul_le_mul_of_nonneg_left (hC N) (norm_nonneg _)
        _ = C * ‖recurrenceMultiplier a q N‖ := by ring
    · convert tendsto_const_nhds.mul hmult.norm using 1 <;> (try rfl) <;> simp
  have hconstant : Tendsto (fun _N : ℕ => clearedDefect a b q)
      atTop (𝓝 (clearedDefect a b q)) := tendsto_const_nhds
  have hzero : Tendsto (fun _N : ℕ => clearedDefect a b q)
      atTop (𝓝 0) := by
    apply hproduct.congr'
    exact Eventually.of_forall fun N => (clearedDefect_iterate a b q hq N).symm
  have hdefect : clearedDefect a b q = 0 := tendsto_nhds_unique hconstant hzero
  unfold clearedStatement clearedDefect at *
  exact sub_eq_zero.mp hdefect

/-- On the literal locus, the displayed left series is genuinely summable;
the source-facing theorem does not rely on the totalized value of a
nonsummable `tsum`. -/
theorem leftTerm_summable_of_literalDomain
    (a b q : ℂ) (h : literalDomain a b q) :
    Summable (leftTerm a b q) := by
  apply (summable_mul_left_iff h.2.2.2.2).mp
  exact (clearedLeftTerm_summable a b q h.1).congr fun n =>
    (leftTerm_bridge a b q h n).symm

/-- On the literal locus, the displayed inner right series is genuinely
summable. The finite-prefix hypothesis also makes its complete `b` product
nonzero. -/
theorem rightInnerTerm_summable_of_literalDomain
    (a b q : ℂ) (h : literalDomain a b q) :
    Summable (rightInnerTerm a b q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)
  have hbInfinity :
      qPochhammerInfinity (b * q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (b * q ^ 2) (q ^ 2) hq2 h.2.2.2.1
  apply (summable_mul_left_iff hbInfinity).mp
  apply (clearedRightTerm_summable a b q h.1).congr
  intro n
  calc
    clearedRightTerm a b q n =
        aInfinity a q *
          (qPochhammerInfinity (b * q ^ 2) (q ^ 2) / aInfinity a q *
            rightInnerTerm a b q n) :=
      (rightTerm_bridge a b q h n).symm
    _ = qPochhammerInfinity (b * q ^ 2) (q ^ 2) *
          rightInnerTerm a b q n := by
      field_simp [h.2.2.2.2]

/-- The Andrews--Berndt quotient interpretation is restored only on its
explicit literal locus. -/
theorem entry437_literal_identity
    (a b q : ℂ) (h : literalDomain a b q) :
    statement a b q := by
  unfold statement
  apply mul_left_cancel₀ h.2.2.2.2
  calc
    aInfinity a q * leftSeries a b q = clearedLeftSeries a b q :=
      leftSeries_bridge a b q h
    _ = clearedRightSeries a b q := entry437_cleared_identity a b q h.1
    _ = aInfinity a q * rightSeries a b q :=
      (rightSeries_bridge a b q h).symm

end

end RNotes.PartII.Chapter04.Entry_4_3_7


