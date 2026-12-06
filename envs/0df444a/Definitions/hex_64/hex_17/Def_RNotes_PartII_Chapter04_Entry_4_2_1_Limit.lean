-- Prove2me | Definitions.hex_64.hex_17.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Limit
-- name    : RNotes_PartII_Chapter04_Entry_4_2_1_Limit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:46:03.640083+00:00
-- url     : https://prove2.me/theorems/6417b182-1949-5232-bd13-dd14294fe020
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_1_Limit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_1_Limit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_1_Limit of the rnote repository at 10f18208.

import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6
import Definitions.hex_6e.hex_b2.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.1: the regular Bailey-chain limit

The finite two-step Bailey identity is passed to infinity by two dominated
convergence arguments.  The theorem in this file remains on the regular
parameter locus because the classical unit alpha coefficient contains the
source's removable quotient by `1-a`.  Continuation across that locus is a
separate step.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_1

open RNotes
open RNotes.Foundation.BaileyUnitPair
open Filter
open scoped Topology

noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) / Upstream.finiteQPoch q q n

noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

noncomputable def genericMiddleTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (2 * n) * q ^ (2 * n ^ 2) * classicalUnitAlpha a q n

noncomputable def genericMiddleSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, genericMiddleTerm a q n

theorem quadraticWeight_eq_thetaNatTerm (a q : ℂ) (n : ℕ) :
    a ^ n * q ^ (n ^ 2) = thetaNatTerm (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp [thetaNatTerm]
  | succ n ih =>
      rw [thetaNatTerm_succ, ← ih, pow_succ]
      have hsquare : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      rw [hsquare, pow_add]
      have hodd : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
        rw [pow_add, pow_one, ← pow_mul]
        ring
      rw [hodd]
      ring

theorem doubledQuadraticWeight_eq_thetaNatTerm (a q : ℂ) (n : ℕ) :
    a ^ (2 * n) * q ^ (2 * n ^ 2) =
      thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n := by
  unfold thetaNatTerm
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  calc
    a ^ (2 * n) * q ^ (2 * n ^ 2) =
        a ^ (2 * n) * q ^ (2 * n + 4 * Nat.choose n 2) := by
      congr 2
      omega
    _ = a ^ (2 * n) * q ^ (2 * n) * q ^ (4 * Nat.choose n 2) := by
      rw [pow_add]
      ring

theorem leftTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (leftTerm a q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hinf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hinf
  have hC0 : 0 ≤ C :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hC 0)
  have hmajor : Summable (fun n : ℕ =>
      C * ‖thetaNatTerm (a * q) (q ^ 2) n‖) :=
    (summable_thetaNatTerm (a * q) (q ^ 2) hq2).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [leftTerm, div_eq_mul_inv, norm_mul,
    quadraticWeight_eq_thetaNatTerm]
  calc
    _ ≤ ‖thetaNatTerm (a * q) (q ^ 2) n‖ * C :=
      mul_le_mul_of_nonneg_left (hC n)
        (norm_nonneg (thetaNatTerm (a * q) (q ^ 2) n))
    _ = _ := by ring

theorem genericMiddleTerm_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (genericMiddleTerm a q) := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Cpoch, hCpoch⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound a q hq
  have hinf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cinv, hCinv⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hinf
  have hCpoch0 : 0 ≤ Cpoch :=
    (norm_nonneg (Upstream.finiteQPoch a q 0)).trans (hCpoch 0)
  have hCinv0 : 0 ≤ Cinv :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCinv 0)
  let C : ℝ := Cpoch * (1 + ‖a‖) * Cinv * ‖(1 - a)⁻¹‖
  have hmajor : Summable (fun n : ℕ =>
      C * ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖) :=
    (summable_thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) hq4).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hqpow : ‖q ^ (2 * n)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hfactor : ‖1 - a * q ^ (2 * n)‖ ≤ 1 + ‖a‖ := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ (2 * n)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖a‖ := by
        rw [norm_one, norm_mul]
        have hmul := mul_le_of_le_one_right (norm_nonneg a) hqpow
        linarith
  have hchoose : ‖q‖ ^ Nat.choose n 2 ≤ 1 := by
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hweight :
      ‖a‖ ^ (2 * n) * ‖q‖ ^ (2 * n ^ 2) =
        ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖ := by
    simpa only [norm_mul, norm_pow] using
      congrArg norm (doubledQuadraticWeight_eq_thetaNatTerm a q n)
  rw [genericMiddleTerm, classicalUnitAlpha, div_eq_mul_inv]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  rw [hweight]
  change
    ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖ *
        (‖Upstream.finiteQPoch a q n‖ *
          ‖1 - a * q ^ (2 * n)‖ *
          ‖q‖ ^ Nat.choose n 2 *
          ‖(Upstream.finiteQPoch q q n * (1 - a))⁻¹‖) ≤
      C * ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖
  unfold C
  rw [mul_inv, norm_mul]
  calc
    _ ≤ ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖ *
        (Cpoch * (1 + ‖a‖) * 1 *
          (Cinv * ‖(1 - a)⁻¹‖)) := by
      gcongr
      · exact hCpoch n
      · exact hCinv n
    _ = (Cpoch * (1 + ‖a‖) * Cinv * ‖(1 - a)⁻¹‖) *
        ‖thetaNatTerm (a ^ 2 * q ^ 2) (q ^ 4) n‖ := by ring
    _ = _ := by ring

noncomputable def leftCutoffCoeff (q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then
    qPochhammerInfinity q q *
      (Upstream.finiteQPoch q q (N - k))⁻¹
  else
    0

noncomputable def leftCutoffTerm (a q : ℂ) (N k : ℕ) : ℂ :=
  leftCutoffCoeff q N k * leftTerm a q k

theorem leftCutoffCoeff_tendsto (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => leftCutoffCoeff q N k) atTop (𝓝 1) := by
  have hP := tendsto_finiteQPoch_atTop q q hq
  have hinf := eulerPochhammerInfinity_ne_zero q hq
  have hsub := hP.comp (Filter.tendsto_sub_atTop_nat k)
  have hconst : Tendsto
      (fun _ : ℕ => qPochhammerInfinity q q) atTop
      (𝓝 (qPochhammerInfinity q q)) := tendsto_const_nhds
  have hmain := hconst.mul (hsub.inv₀ hinf)
  have hevent : ∀ᶠ N : ℕ in atTop,
      leftCutoffCoeff q N k =
        qPochhammerInfinity q q *
          (Upstream.finiteQPoch q q (N - k))⁻¹ := by
    filter_upwards [eventually_ge_atTop k] with N hN
    simp [leftCutoffCoeff, hN]
  rw [← mul_inv_cancel₀ hinf]
  exact hmain.congr' (hevent.mono fun _ h => h.symm)

theorem exists_leftCutoffCoeff_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, ‖leftCutoffCoeff q N k‖ ≤ C := by
  have hinf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cinv, hCinv⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hinf
  have hCinv0 : 0 ≤ Cinv :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCinv 0)
  refine ⟨‖qPochhammerInfinity q q‖ * Cinv,
    mul_nonneg (norm_nonneg _) hCinv0, fun N k => ?_⟩
  unfold leftCutoffCoeff
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hCinv (N - k)) (norm_nonneg _)
  · simp only [norm_zero]
    exact mul_nonneg (norm_nonneg _) hCinv0

theorem leftCutoffTerm_tendsto
    (a q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => leftCutoffTerm a q N k) atTop
      (𝓝 (leftTerm a q k)) := by
  simpa [leftCutoffTerm] using
    (leftCutoffCoeff_tendsto q hq k).mul_const (leftTerm a q k)

theorem leftCutoffTerm_tsum_tendsto (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, leftCutoffTerm a q N k) atTop
      (𝓝 (leftSeries a q)) := by
  obtain ⟨C, hC0, hC⟩ := exists_leftCutoffCoeff_norm_bound q hq
  have hbound : Summable (fun k : ℕ => C * ‖leftTerm a q k‖) :=
    (leftTerm_summable a q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => leftCutoffTerm_tendsto a q hq k)
  exact Eventually.of_forall fun N k => by
    rw [leftCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)

theorem finiteLeft_eq_cutoff_tsum (a q : ℂ) (N : ℕ) :
    qPochhammerInfinity q q * finiteLeft a q N =
      ∑' k : ℕ, leftCutoffTerm a q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · unfold finiteLeft
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    unfold leftCutoffTerm leftCutoffCoeff leftTerm
    rw [if_pos hkN]
    simp only [RNotesQseries.qPoch_q_eq_qPochhammer]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · intro k hk
    have hkN : ¬k ≤ N := by
      intro hle
      apply hk
      exact Finset.mem_range.mpr (by omega)
    simp [leftCutoffTerm, leftCutoffCoeff, hkN]

theorem finiteLeft_tendsto (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPochhammerInfinity q q * finiteLeft a q N)
      atTop (𝓝 (leftSeries a q)) := by
  simpa only [finiteLeft_eq_cutoff_tsum] using
    leftCutoffTerm_tsum_tendsto a q hq

theorem aq_finiteQPoch_ne_zero
    (a q : ℂ) (hreg : PairRegular a q) :
    ∀ n : ℕ, Upstream.finiteQPoch (a * q) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro n
  change 1 - (a * q) * q ^ n ≠ 0
  convert hreg.2 (n + 1) using 1 <;> (try rfl)
  rw [pow_succ]
  ring

theorem aqPochhammerInfinity_ne_zero
    (a q : ℂ) (hreg : PairRegular a q) :
    qPochhammerInfinity (a * q) q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_finiteQPoch
    (a * q) q hreg.1 (aq_finiteQPoch_ne_zero a q hreg)

noncomputable def middleCutoffCoeff (a q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then
    qPochhammerInfinity q q * qPochhammerInfinity (a * q) q *
      (Upstream.finiteQPoch q q (N - k))⁻¹ *
      (Upstream.finiteQPoch (a * q) q (N + k))⁻¹
  else
    0

noncomputable def middleCutoffTerm (a q : ℂ) (N k : ℕ) : ℂ :=
  middleCutoffCoeff a q N k * genericMiddleTerm a q k

theorem middleCutoffCoeff_tendsto
    (a q : ℂ) (hreg : PairRegular a q) (k : ℕ) :
    Tendsto (fun N : ℕ => middleCutoffCoeff a q N k) atTop (𝓝 1) := by
  have hqP := tendsto_finiteQPoch_atTop q q hreg.1
  have haqP := tendsto_finiteQPoch_atTop (a * q) q hreg.1
  have hqInf := eulerPochhammerInfinity_ne_zero q hreg.1
  have haqInf := aqPochhammerInfinity_ne_zero a q hreg
  have hsub := hqP.comp (Filter.tendsto_sub_atTop_nat k)
  have hadd := haqP.comp (tendsto_add_atTop_nat k)
  have hqconst : Tendsto
      (fun _ : ℕ => qPochhammerInfinity q q) atTop
      (𝓝 (qPochhammerInfinity q q)) := tendsto_const_nhds
  have haqconst : Tendsto
      (fun _ : ℕ => qPochhammerInfinity (a * q) q) atTop
      (𝓝 (qPochhammerInfinity (a * q) q)) := tendsto_const_nhds
  have hmain :=
    (((hqconst.mul haqconst).mul (hsub.inv₀ hqInf)).mul
      (hadd.inv₀ haqInf))
  have hevent : ∀ᶠ N : ℕ in atTop,
      middleCutoffCoeff a q N k =
        qPochhammerInfinity q q * qPochhammerInfinity (a * q) q *
          (Upstream.finiteQPoch q q (N - k))⁻¹ *
          (Upstream.finiteQPoch (a * q) q (N + k))⁻¹ := by
    filter_upwards [eventually_ge_atTop k] with N hN
    simp [middleCutoffCoeff, hN]
  have hlimit :
      qPochhammerInfinity q q * qPochhammerInfinity (a * q) q *
          (qPochhammerInfinity q q)⁻¹ *
          (qPochhammerInfinity (a * q) q)⁻¹ = 1 := by
    field_simp [hqInf, haqInf]
  rw [← hlimit]
  exact hmain.congr' (hevent.mono fun _ h => h.symm)

theorem exists_middleCutoffCoeff_norm_bound
    (a q : ℂ) (hreg : PairRegular a q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, ‖middleCutoffCoeff a q N k‖ ≤ C := by
  have hqInf := eulerPochhammerInfinity_ne_zero q hreg.1
  have haqInf := aqPochhammerInfinity_ne_zero a q hreg
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hreg.1 hqInf
  obtain ⟨Ca, hCa⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a * q) q hreg.1 haqInf
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  have hCa0 : 0 ≤ Ca :=
    (norm_nonneg (Upstream.finiteQPoch (a * q) q 0)⁻¹).trans (hCa 0)
  let C := ‖qPochhammerInfinity q q‖ *
    ‖qPochhammerInfinity (a * q) q‖ * Cq * Ca
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC0, fun N k => ?_⟩
  unfold middleCutoffCoeff
  split_ifs
  · dsimp [C]
    simp only [norm_mul]
    gcongr
    · exact hCq (N - k)
    · exact hCa (N + k)
  · simpa using hC0

theorem middleCutoffTerm_tendsto
    (a q : ℂ) (hreg : PairRegular a q) (k : ℕ) :
    Tendsto (fun N : ℕ => middleCutoffTerm a q N k) atTop
      (𝓝 (genericMiddleTerm a q k)) := by
  simpa [middleCutoffTerm] using
    (middleCutoffCoeff_tendsto a q hreg k).mul_const
      (genericMiddleTerm a q k)

theorem middleCutoffTerm_tsum_tendsto
    (a q : ℂ) (hreg : PairRegular a q) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, middleCutoffTerm a q N k) atTop
      (𝓝 (genericMiddleSeries a q)) := by
  obtain ⟨C, hC0, hC⟩ := exists_middleCutoffCoeff_norm_bound a q hreg
  have hbound : Summable (fun k : ℕ => C * ‖genericMiddleTerm a q k‖) :=
    (genericMiddleTerm_summable a q hreg.1).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => middleCutoffTerm_tendsto a q hreg k)
  exact Eventually.of_forall fun N k => by
    rw [middleCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)

theorem finiteRight_eq_cutoff_tsum (a q : ℂ) (N : ℕ) :
    qPochhammerInfinity q q * qPochhammerInfinity (a * q) q *
        finiteRight a q N =
      ∑' k : ℕ, middleCutoffTerm a q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · unfold finiteRight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    unfold middleCutoffTerm middleCutoffCoeff genericMiddleTerm
    rw [if_pos hkN]
    simp only [RNotesQseries.qPoch_q_eq_qPochhammer]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · intro k hk
    have hkN : ¬k ≤ N := by
      intro hle
      apply hk
      exact Finset.mem_range.mpr (by omega)
    simp [middleCutoffTerm, middleCutoffCoeff, hkN]

theorem finiteRight_tendsto
    (a q : ℂ) (hreg : PairRegular a q) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity q q * qPochhammerInfinity (a * q) q *
          finiteRight a q N)
      atTop (𝓝 (genericMiddleSeries a q)) := by
  simpa only [finiteRight_eq_cutoff_tsum] using
    middleCutoffTerm_tsum_tendsto a q hreg

/-- The first equality of Entry 4.2.1 on the locus where its displayed
quotient and the Bailey-pair denominators are literal. -/
theorem first_identity_regular
    (a q : ℂ) (hreg : PairRegular a q) :
    qPochhammerInfinity (a * q) q * leftSeries a q =
      genericMiddleSeries a q := by
  have hleft : Tendsto
      (fun N : ℕ => qPochhammerInfinity (a * q) q *
        (qPochhammerInfinity q q * finiteLeft a q N))
      atTop
      (𝓝 (qPochhammerInfinity (a * q) q * leftSeries a q)) :=
    (finiteLeft_tendsto a q hreg.1).const_mul _
  have hright := finiteRight_tendsto a q hreg
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Eventually.of_forall fun N => by
    dsimp only
    rw [finite_identity a q hreg N]
    ring

end RNotes.PartII.Chapter04.Entry_4_2_1


