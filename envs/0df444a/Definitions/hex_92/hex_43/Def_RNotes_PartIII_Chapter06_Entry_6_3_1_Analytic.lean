-- Prove2me | Definitions.hex_92.hex_43.Def_RNotes_PartIII_Chapter06_Entry_6_3_1_Analytic
-- name    : RNotes_PartIII_Chapter06_Entry_6_3_1_Analytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:35:20.38239+00:00
-- url     : https://prove2.me/theorems/92437e8c-fad6-54a9-9c6b-570fdfffc8b5
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_3_1_Analytic
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 47 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic of the rnote repository at 10f18208.

import Definitions.hex_33.hex_3c.Def_RNotes_PartIII_Chapter06_Entry_6_3_1
import Definitions.hex_4a.hex_55.Def_RNotes_PartIII_Basic
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_5f.hex_14.Def_RNotesQseries_Chapter19_JacobiTripleSignChar
import Definitions.hex_82.hex_ec.Def_RNotesQseries_Chapter01
import Definitions.hex_64.hex_8b.Def_RNotesQseries_Chapter04
import Definitions.hex_92.hex_1f.Def_RNotesQseries_Pending_Chapter16_MBI
import Definitions.hex_33.hex_63.Def_RNotesQseries_Pending_RR_TaylorBridge
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option maxHeartbeats 0

namespace RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic

open PowerSeries
open Filter Topology
open scoped BigOperators

open RNotesQseries.PartIV.Ch19
open RNotesQseries.PartI.Ch04
open RNotesQseries.Pending.RRTaylorBridge
open RNotes.PartIII.Chapter06.Entry_6_3_1

/-! ### Formal power series definitions -/

/-- The formal LHS: Σ p(7n+5) X^n as a power series -/
noncomputable def formalLHS : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (partition (7 * n + 5) : ℂ))

/-- The formal RHS1: 7 * (expand 7 qPochInfPS)^3 * partitionGenFun^4 -/
noncomputable def formalRHS1 : PowerSeries ℂ :=
  7 * (PowerSeries.expand 7 (by decide) (qPochInfPS ℂ)) ^ 3 *
      (partitionGenFun ℂ) ^ 4

/-- The formal RHS2: 49 * X * (expand 7 qPochInfPS)^7 * partitionGenFun^8 -/
noncomputable def formalRHS2 : PowerSeries ℂ :=
  49 * X * (PowerSeries.expand 7 (by decide) (qPochInfPS ℂ)) ^ 7 *
          (partitionGenFun ℂ) ^ 8

/-- The combined formal RHS -/
noncomputable def formalRHS : PowerSeries ℂ := formalRHS1 + formalRHS2

/-! ### LHS coefficient sum -/

/-- The LHS tsum equals the coefficient tsum -/
lemma lhs_eq_coeff_tsum (q : ℂ) :
    (∑' n : ℕ, (partition (7 * n + 5) : ℂ) * q ^ n) =
      ∑' n : ℕ, (formalLHS).coeff n * q ^ n := by
  simp [formalLHS, PowerSeries.coeff_mk]

/-! ### HasSum lemmas for qPochInfPS and expand -/

/--
The Euler pentagonal infinite product has HasSum at q for |q| < 1.
-/
lemma hasSum_qPochInfPS (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n => (qPochInfPS ℂ).coeff n * q ^ n) (eulerPentagonalInfiniteProduct q) := by
  have hz5_norm : ‖q‖ < 1 := hq
  have hz5_mem : q ∈ Metric.eball (0 : ℂ) (1 : ENNReal) := by
    have hz5_met : q ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz5_norm
    have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := by simp
    rw [h1, Metric.eball_ofReal]
    exact hz5_met
  have hsum0 := hasFPowerSeriesOnBall_eulerPentagonalInfiniteProduct.hasSum hz5_mem
  simpa [qPochInfFMLS, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    zero_add, mul_comm] using hsum0

/-- Equivalence between ℕ and the multiples of d -/
noncomputable def multiplesEquiv (d : ℕ) (hd : 0 < d) :
    ℕ ≃ {k : ℕ // d ∣ k} where
  toFun m := ⟨d * m, ⟨m, rfl⟩⟩
  invFun k := k.1 / d
  left_inv m := by simp [Nat.mul_div_right m hd]
  right_inv k := by
    cases k with
    | mk k hk =>
      simp [Subtype.ext_iff]
      rw [← Nat.mul_comm, Nat.div_mul_cancel hk]

/--
If P has HasSum at q^d, then (expand d P) has HasSum at q.
-/
lemma hasSum_expand_coeff_mul_pow
    (P : PowerSeries ℂ) (d : ℕ) (hd : d ≠ 0) (q a : ℂ)
    (h : HasSum (fun n => P.coeff n * (q ^ d) ^ n) a) :
    HasSum (fun k => (PowerSeries.expand d hd P).coeff k * q ^ k) a := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let f : ℕ → ℂ := fun k => (PowerSeries.expand d hd P).coeff k * q ^ k
  have hf_support : Function.support f ⊆ {k : ℕ | d ∣ k} := by
    intro k hk
    by_contra hkd
    have hnot : ¬ d ∣ k := hkd
    exact hk (by
      dsimp [f]
      rw [PowerSeries.coeff_expand, if_neg hnot]
      simp)
  have hsub : HasSum (f ∘ (fun k : {k : ℕ // d ∣ k} => k.1)) a := by
    rw [← (multiplesEquiv d hdpos).hasSum_iff]
    convert h using 1
    ext m
    dsimp [f, multiplesEquiv]
    rw [PowerSeries.coeff_expand]
    have hdiv : d ∣ d * m := dvd_mul_right d m
    simp [hdiv, Nat.mul_div_right m hdpos, pow_mul]
  exact (hasSum_subtype_iff_of_support_subset hf_support).mp hsub

/-! ### HasSum lemmas for products -/

/--
If two power series have HasSum at z, then their product also has HasSum at z.
-/
lemma hasSum_coeff_mul_of_hasSum
    (P Q : PowerSeries ℂ) (z p qv : ℂ)
    (hP : HasSum (fun k : ℕ => P.coeff k * z ^ k) p)
    (hQ : HasSum (fun k : ℕ => Q.coeff k * z ^ k) qv)
    (hPnorm : Summable fun k : ℕ => ‖P.coeff k * z ^ k‖)
    (hQnorm : Summable fun k : ℕ => ‖Q.coeff k * z ^ k‖) :
    HasSum (fun n : ℕ => (P * Q).coeff n * z ^ n) (p * qv) := by
  let f : ℕ → ℂ := fun k => P.coeff k * z ^ k
  let g : ℕ → ℂ := fun k => Q.coeff k * z ^ k
  have hconv :
      HasSum (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), f k * g (n - k))
        ((∑' n, f n) * (∑' n, g n)) :=
    hasSum_sum_range_mul_of_summable_norm hPnorm hQnorm
  have htarget : (∑' n, f n) * (∑' n, g n) = p * qv := by
    rw [hP.tsum_eq, hQ.tsum_eq]
  rw [htarget] at hconv
  refine hconv.congr_fun ?_
  intro n
  try dsimp [f, g]
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b : ℕ => P.coeff a * Q.coeff b * z ^ n) n]
  apply Finset.sum_congr rfl
  intro k hk
  have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow : z ^ n = z ^ k * z ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  rw [hpow]
  ring

/-! ### HasSum lemmas for powers -/

/--
If a power series has HasSum at z, then its m-th power also has HasSum at z.
-/
lemma hasSum_coeff_pow_of_hasSum
    (P : PowerSeries ℂ) (z p : ℂ) (m : ℕ)
    (hP : HasSum (fun k : ℕ => P.coeff k * z ^ k) p)
    (hPnorm : Summable fun k : ℕ => ‖P.coeff k * z ^ k‖) :
    HasSum (fun n : ℕ => (P ^ m).coeff n * z ^ n) (p ^ m) := by
  have h : ∀ m : ℕ, HasSum (fun n => (P ^ m).coeff n * z ^ n) (p ^ m) ∧
      Summable fun n : ℕ => ‖(P ^ m).coeff n * z ^ n‖ := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [pow_zero]
        exact hasSum_single 0 (by simp_all)
      · -- P^0 = 1, so (P^0).coeff n = if n = 0 then 1 else 0
        -- The series is 1, 0, 0, ... which is summable
        rw [pow_zero]
        have : (fun n : ℕ => ‖(1 : PowerSeries ℂ).coeff n * z ^ n‖) = (fun n : ℕ => if n = 0 then 1 else 0) := by
          funext n
          by_cases hn : n = 0 <;> simp [hn] <;> norm_num
        rw [this]
        -- Sum of (if n = 0 then 1 else 0) is just 1, which is summable
        exact (hasSum_single 0 (by norm_num)).summable
    | succ m ih =>
      rcases ih with ⟨hPm, hPmnorm⟩
      constructor
      · have hprod := hasSum_coeff_mul_of_hasSum (P ^ m) P z (p ^ m) p hPm hP hPmnorm hPnorm
        simpa [pow_succ, mul_comm] using hprod
      · -- Summable of norms for P^(m+1) = P^m * P
        -- Use the Cauchy product: the convolution of two summable sequences is summable
        have : Summable fun n : ℕ => ‖(P ^ (m + 1)).coeff n * z ^ n‖ := by
          rw [show P ^ (m + 1) = P ^ m * P by simp [pow_succ]]
          let f : ℕ → ℂ := fun k => (P ^ m).coeff k * z ^ k
          let g : ℕ → ℂ := fun k => P.coeff k * z ^ k
          have hconvnorm := summable_norm_sum_mul_range_of_summable_norm hPmnorm hPnorm
          refine hconvnorm.congr ?_
          intro n
          try dsimp [f, g]
          congr 1
          rw [PowerSeries.coeff_mul, Finset.sum_mul]
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b : ℕ => (P ^ m).coeff a * P.coeff b * z ^ n) n]
          apply Finset.sum_congr rfl
          intro k hk
          have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          have hpow : z ^ n = z ^ k * z ^ (n - k) := by
            rw [← pow_add, Nat.add_sub_of_le hk_le]
          rw [hpow]
          ring
        exact this
  exact (h m).1

/--
If a power series has HasSum at z, then its m-th power also has HasSum at z,
and the coefficients are absolutely summable.
-/
lemma hasSum_coeff_pow_of_hasSum_full
    (P : PowerSeries ℂ) (z p : ℂ) (m : ℕ)
    (hP : HasSum (fun k : ℕ => P.coeff k * z ^ k) p)
    (hPnorm : Summable fun k : ℕ => ‖P.coeff k * z ^ k‖) :
    HasSum (fun n : ℕ => (P ^ m).coeff n * z ^ n) (p ^ m) ∧
    Summable fun n : ℕ => ‖(P ^ m).coeff n * z ^ n‖ := by
  have h : ∀ m : ℕ, HasSum (fun n => (P ^ m).coeff n * z ^ n) (p ^ m) ∧
      Summable fun n : ℕ => ‖(P ^ m).coeff n * z ^ n‖ := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [pow_zero]
        exact hasSum_single 0 (by simp_all)
      · -- P^0 = 1, so (P^0).coeff n = if n = 0 then 1 else 0
        -- The series is 1, 0, 0, ... which is summable
        rw [pow_zero]
        have : (fun n : ℕ => ‖(1 : PowerSeries ℂ).coeff n * z ^ n‖) = (fun n : ℕ => if n = 0 then 1 else 0) := by
          funext n
          by_cases hn : n = 0 <;> simp [hn] <;> norm_num
        rw [this]
        -- Sum of (if n = 0 then 1 else 0) is just 1, which is summable
        exact (hasSum_single 0 (by norm_num)).summable
    | succ m ih =>
      rcases ih with ⟨hPm, hPmnorm⟩
      constructor
      · have hprod := hasSum_coeff_mul_of_hasSum (P ^ m) P z (p ^ m) p hPm hP hPmnorm hPnorm
        simpa [pow_succ, mul_comm] using hprod
      · -- Summable of norms for P^(m+1) = P^m * P
        -- Use the Cauchy product: the convolution of two summable sequences is summable
        have : Summable fun n : ℕ => ‖(P ^ (m + 1)).coeff n * z ^ n‖ := by
          rw [show P ^ (m + 1) = P ^ m * P by simp [pow_succ]]
          let f : ℕ → ℂ := fun k => (P ^ m).coeff k * z ^ k
          let g : ℕ → ℂ := fun k => P.coeff k * z ^ k
          have hconvnorm := summable_norm_sum_mul_range_of_summable_norm hPmnorm hPnorm
          refine hconvnorm.congr ?_
          intro n
          try dsimp [f, g]
          congr 1
          rw [PowerSeries.coeff_mul, Finset.sum_mul]
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b : ℕ => (P ^ m).coeff a * P.coeff b * z ^ n) n]
          apply Finset.sum_congr rfl
          intro k hk
          have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          have hpow : z ^ n = z ^ k * z ^ (n - k) := by
            rw [← pow_add, Nat.add_sub_of_le hk_le]
          rw [hpow]
          ring
        exact this
  exact h m

/-! ### The partition generating function HasSum -/

/-! #### psFMLS bridge lemmas (from Chapter16_MBI.lean) -/

/-- Bridge from PowerSeries to FormalMultilinearSeries -/
private noncomputable def psFMLS (P : PowerSeries ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => P.coeff n)

/-- psFMLS P applied to z gives P.coeff n * z^n -/
private lemma psFMLS_apply_eq (P : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    psFMLS P n (fun _ : Fin n => z) = P.coeff n * z ^ n := by
  rw [psFMLS, FormalMultilinearSeries.ofScalars_apply_eq]
  rw [smul_eq_mul]

/-- Equality of psFMLS implies equality of PowerSeries -/
private lemma psFMLS_ext {P Q : PowerSeries ℂ}
    (h : psFMLS P = psFMLS Q) : P = Q := by
  ext n
  have hcoeff := congrFun (congrArg FormalMultilinearSeries.coeff h) n
  simpa [psFMLS, FormalMultilinearSeries.coeff_ofScalars] using hcoeff

/-- The analytic inverse of eulerPentagonalInfiniteProduct -/
private noncomputable def invEuler (z : ℂ) : ℂ :=
  (eulerPentagonalInfiniteProduct z)⁻¹

/-- Taylor series of invEuler at 0 -/
private noncomputable def invEulerTaylorPS : PowerSeries ℂ :=
  PowerSeries.mk (fun n => iteratedDeriv n invEuler 0 / n.factorial)

/-- eulerPentagonalInfiniteProduct is analytic at z for ‖z‖ < 1 -/
private lemma analyticAt_euler_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ eulerPentagonalInfiniteProduct z := by
  have hzmem : z ∈ Metric.eball (0 : ℂ) (1 : ENNReal) := by
    have hzmet : z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := by simp
    rw [h1, Metric.eball_ofReal]
    exact hzmet
  exact hasFPowerSeriesOnBall_eulerPentagonalInfiniteProduct.analyticAt_of_mem hzmem

/-- invEuler is analytic at 0 -/
private lemma analyticAt_invEuler_zero : AnalyticAt ℂ invEuler 0 := by
  have hE : AnalyticAt ℂ eulerPentagonalInfiniteProduct (0 : ℂ) :=
    analyticAt_euler_of_norm_lt_one (by norm_num)
  have hE0 : eulerPentagonalInfiniteProduct (0 : ℂ) ≠ 0 :=
    eulerPentagonalInfiniteProduct_ne_zero 0 (by norm_num)
  exact hE.inv hE0

/-- invEuler has a HasFPowerSeriesAt at 0 with Taylor series -/
private theorem hasFPowerSeriesAt_invEuler_taylor :
    HasFPowerSeriesAt invEuler (psFMLS invEulerTaylorPS) 0 := by
  have h := analyticAt_invEuler_zero.hasFPowerSeriesAt
  simpa [psFMLS, invEulerTaylorPS, PowerSeries.coeff_mk] using h

/-- eulerPentagonalInfiniteProduct has HasFPowerSeriesAt at 0 -/
private theorem hasFPowerSeriesAt_euler :
    HasFPowerSeriesAt eulerPentagonalInfiniteProduct
      (psFMLS (qPochInfPS ℂ)) 0 := by
  have h : psFMLS (qPochInfPS ℂ) = qPochInfFMLS := rfl
  rw [h]
  exact ⟨1, hasFPowerSeriesOnBall_eulerPentagonalInfiniteProduct⟩

/-- The constant function 1 has HasFPowerSeriesAt -/
private theorem hasFPowerSeriesAt_one :
    HasFPowerSeriesAt (fun _ : ℂ => (1 : ℂ))
      (psFMLS (1 : PowerSeries ℂ)) 0 := by
  rw [hasFPowerSeriesAt_iff']
  filter_upwards [Filter.univ_mem] with z _hz
  simpa [psFMLS, PowerSeries.coeff_one,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
    (hasSum_single (0 : ℕ)
      (f := fun n : ℕ => if n = 0 then z ^ n else 0)
      (by intro b hb; simp [hb]))

/-- Summable norm of coefficients from radius -/
private lemma summable_norm_coeff_of_radius
    (P : PowerSeries ℂ) (s : NNReal)
    (hs : (s : ENNReal) < (psFMLS P).radius) :
    Summable fun n : ℕ => ‖P.coeff n * (((s : ℝ) : ℂ)) ^ n‖ := by
  have h := (psFMLS P).summable_norm_mul_pow hs
  convert h using 1
  ext n
  rw [psFMLS, FormalMultilinearSeries.ofScalars_norm]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg s.coe_nonneg]

/-- Summable norm of coefficients from apply -/
private lemma summable_norm_coeff_of_apply
    (P : PowerSeries ℂ) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) (psFMLS P).radius) :
    Summable fun n : ℕ => ‖P.coeff n * z ^ n‖ := by
  have h := (psFMLS P).summable_norm_apply hz
  convert h using 1
  ext n
  rw [psFMLS_apply_eq]

/-- Summable norm of product coefficients -/
private lemma summable_norm_coeff_mul_of_summable_norm
    (P Q : PowerSeries ℂ) (z : ℂ)
    (hPnorm : Summable fun k : ℕ => ‖P.coeff k * z ^ k‖)
    (hQnorm : Summable fun k : ℕ => ‖Q.coeff k * z ^ k‖) :
    Summable fun n : ℕ => ‖(P * Q).coeff n * z ^ n‖ := by
  let f : ℕ → ℂ := fun k => P.coeff k * z ^ k
  let g : ℕ → ℂ := fun k => Q.coeff k * z ^ k
  have hconvnorm := summable_norm_sum_mul_range_of_summable_norm hPnorm hQnorm
  refine hconvnorm.congr ?_
  intro n
  try dsimp [f, g]
  congr 1
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b : ℕ => P.coeff a * Q.coeff b * z ^ n) n]
  apply Finset.sum_congr rfl
  intro k hk
  have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow : z ^ n = z ^ k * z ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  rw [hpow]
  ring

/-- Radius of product is at least min of radii -/
private lemma psFMLS_mul_radius_le
    {P Q : PowerSeries ℂ} {rP rQ : ENNReal}
    (hPr : rP ≤ (psFMLS P).radius)
    (hQr : rQ ≤ (psFMLS Q).radius) :
    min rP rQ ≤ (psFMLS (P * Q)).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro s hs
  have hsP : (s : ENNReal) < (psFMLS P).radius := by
    have h1 : (s : ENNReal) < rP := lt_of_lt_of_le hs (min_le_left _ _)
    exact lt_of_lt_of_le h1 hPr
  have hsQ : (s : ENNReal) < (psFMLS Q).radius := by
    have h1 : (s : ENNReal) < rQ := lt_of_lt_of_le hs (min_le_right _ _)
    exact lt_of_lt_of_le h1 hQr
  have hPnorm := summable_norm_coeff_of_radius P s hsP
  have hQnorm := summable_norm_coeff_of_radius Q s hsQ
  have hprod :=
    summable_norm_coeff_mul_of_summable_norm P Q (((s : ℝ) : ℂ)) hPnorm hQnorm
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  convert hprod using 1
  ext n
  rw [psFMLS, FormalMultilinearSeries.ofScalars_norm]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg s.coe_nonneg]

/-- HasFPowerSeriesOnBall for product -/
private lemma hasFPowerSeriesOnBall_mul_ps
    {f g : ℂ → ℂ} {P Q : PowerSeries ℂ} {rP rQ : ENNReal}
    (hP : HasFPowerSeriesOnBall f (psFMLS P) 0 rP)
    (hQ : HasFPowerSeriesOnBall g (psFMLS Q) 0 rQ) :
    HasFPowerSeriesOnBall (fun z => f z * g z) (psFMLS (P * Q)) 0 (min rP rQ) where
  r_le := psFMLS_mul_radius_le hP.r_le hQ.r_le
  r_pos := lt_min hP.r_pos hQ.r_pos
  hasSum := by
    intro z hz
    have hzP : z ∈ Metric.eball (0 : ℂ) rP :=
      Metric.eball_subset_eball (min_le_left _ _) hz
    have hzQ : z ∈ Metric.eball (0 : ℂ) rQ :=
      Metric.eball_subset_eball (min_le_right _ _) hz
    have hzP_rad : z ∈ Metric.eball (0 : ℂ) (psFMLS P).radius :=
      Metric.eball_subset_eball hP.r_le hzP
    have hzQ_rad : z ∈ Metric.eball (0 : ℂ) (psFMLS Q).radius :=
      Metric.eball_subset_eball hQ.r_le hzQ
    have hPs : HasSum (fun n : ℕ => P.coeff n * z ^ n) (f z) := by
      simpa [psFMLS_apply_eq, psFMLS, FormalMultilinearSeries.coeff_ofScalars, mul_comm]
        using hP.hasSum hzP
    have hQs : HasSum (fun n : ℕ => Q.coeff n * z ^ n) (g z) := by
      simpa [psFMLS_apply_eq, psFMLS, FormalMultilinearSeries.coeff_ofScalars, mul_comm]
        using hQ.hasSum hzQ
    have hPnorm := summable_norm_coeff_of_apply P hzP_rad
    have hQnorm := summable_norm_coeff_of_apply Q hzQ_rad
    have hmul :=
      hasSum_coeff_mul_of_hasSum P Q z (f z) (g z) hPs hQs hPnorm hQnorm
    simpa [psFMLS_apply_eq, psFMLS, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hmul

/-- Product of two functions with HasFPowerSeriesAt -/
private lemma hasFPowerSeriesAt_mul_ps
    {f g : ℂ → ℂ} {P Q : PowerSeries ℂ}
    (hP : HasFPowerSeriesAt f (psFMLS P) 0)
    (hQ : HasFPowerSeriesAt g (psFMLS Q) 0) :
    HasFPowerSeriesAt (fun z => f z * g z) (psFMLS (P * Q)) 0 := by
  rcases hP with ⟨rP, hP⟩
  rcases hQ with ⟨rQ, hQ⟩
  exact ⟨min rP rQ, hasFPowerSeriesOnBall_mul_ps hP hQ⟩

/-- invEulerTaylorPS * qPochInfPS = 1 -/
private theorem invEulerTaylorPS_mul_qPoch :
    invEulerTaylorPS * qPochInfPS ℂ = (1 : PowerSeries ℂ) := by
  have hleft :
      HasFPowerSeriesAt
        (fun z : ℂ => invEuler z * eulerPentagonalInfiniteProduct z)
        (psFMLS (invEulerTaylorPS * qPochInfPS ℂ)) 0 :=
    hasFPowerSeriesAt_mul_ps hasFPowerSeriesAt_invEuler_taylor hasFPowerSeriesAt_euler

  have hevent :
      (fun z : ℂ => invEuler z * eulerPentagonalInfiniteProduct z)
        =ᶠ[𝓝 (0 : ℂ)] (fun _ : ℂ => (1 : ℂ)) := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hball] with z hz
    have hz_norm : ‖z‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    have hEne : eulerPentagonalInfiniteProduct z ≠ 0 :=
      eulerPentagonalInfiniteProduct_ne_zero z hz_norm
    simp [invEuler, hEne]

  have huniq :
      psFMLS (invEulerTaylorPS * qPochInfPS ℂ) = psFMLS (1 : PowerSeries ℂ) :=
    hleft.eq_formalMultilinearSeries_of_eventually hasFPowerSeriesAt_one hevent

  exact psFMLS_ext huniq

/-- invEulerTaylorPS = partitionGenFun -/
private theorem invEulerTaylorPS_eq_partitionGenFun :
    invEulerTaylorPS = partitionGenFun ℂ := by
  have hmul :
      invEulerTaylorPS * qPochInfPS ℂ = partitionGenFun ℂ * qPochInfPS ℂ := by
    rw [invEulerTaylorPS_mul_qPoch, partitionGenFun_mul_qPochInfPS]
  exact (isUnit_qPochInfPS ℂ).mul_left_inj.mp hmul

/-- invEuler has HasFPowerSeriesAt with partitionGenFun -/
private theorem hasFPowerSeriesAt_invEuler_partition :
    HasFPowerSeriesAt invEuler (psFMLS (partitionGenFun ℂ)) 0 := by
  simpa [invEulerTaylorPS_eq_partitionGenFun] using hasFPowerSeriesAt_invEuler_taylor

/-- invEuler is differentiable on closed balls of radius R < 1 -/
private theorem differentiableOn_invEuler_closedBall
    (R : NNReal) (hR : (R : ℝ) < 1) :
    DifferentiableOn ℂ invEuler (Metric.closedBall (0 : ℂ) (R : ℝ)) := by
  intro z hz
  have hz_le : ‖z‖ ≤ (R : ℝ) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz_norm : ‖z‖ < 1 := lt_of_le_of_lt hz_le hR
  have hE : AnalyticAt ℂ eulerPentagonalInfiniteProduct z :=
    analyticAt_euler_of_norm_lt_one hz_norm
  have hEne : eulerPentagonalInfiniteProduct z ≠ 0 :=
    eulerPentagonalInfiniteProduct_ne_zero z hz_norm
  exact (hE.inv hEne).differentiableAt.differentiableWithinAt

/-- invEuler has HasFPowerSeriesOnBall with partitionGenFun for any R < 1 -/
private theorem hasFPowerSeriesOnBall_invEuler_partition
    (R : NNReal) (hRpos : 0 < R) (hR : (R : ℝ) < 1) :
    HasFPowerSeriesOnBall invEuler (psFMLS (partitionGenFun ℂ)) 0 (R : ENNReal) := by
  rcases hasFPowerSeriesAt_invEuler_partition with ⟨r0, h0⟩
  have hcauchy :
      HasFPowerSeriesOnBall invEuler (cauchyPowerSeries invEuler 0 R) 0 (R : ENNReal) :=
    (differentiableOn_invEuler_closedBall R hR).hasFPowerSeriesOnBall hRpos
  exact h0.exchange_radius hcauchy

/--
The partition generating function has HasSum at q for |q| < 1,
with sum equal to 1/(q;q)_∞ = 1/eulerPentagonalInfiniteProduct(q).
-/
lemma hasSum_partitionGenFun
    (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum
      (fun n => (partitionGenFun ℂ).coeff n * q ^ n)
      (1 / eulerPentagonalInfiniteProduct q) := by
  let R : NNReal := ⟨(‖q‖ + 1) / 2, by positivity⟩
  have hRpos : 0 < R := by
    change 0 < (‖q‖ + 1) / 2
    nlinarith [norm_nonneg q]
  have hqR : ‖q‖ < (R : ℝ) := by
    change ‖q‖ < (‖q‖ + 1) / 2
    nlinarith [hq]
  have hRlt : (R : ℝ) < 1 := by
    change (‖q‖ + 1) / 2 < 1
    nlinarith [hq]
  have hqmem : q ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    have hqmet : q ∈ Metric.ball (0 : ℂ) (R : ℝ) := by
      simpa [Metric.mem_ball, dist_zero_right] using hqR
    have hRenn : (R : ENNReal) = ENNReal.ofReal (R : ℝ) := by simp
    rw [hRenn, Metric.eball_ofReal]
    exact hqmet
  have hseries :=
    (hasFPowerSeriesOnBall_invEuler_partition R hRpos hRlt).hasSum hqmem
  simpa [invEuler, psFMLS, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, one_div, mul_comm] using hseries

/-! ### Analytic evaluation of the RHS terms -/

/-- The analytic evaluation of the first RHS term -/
noncomputable def analyticRHS1 (q : ℂ) : ℂ :=
  7 * (eulerPentagonalInfiniteProduct (q ^ 7)) ^ 3 /
      (eulerPentagonalInfiniteProduct q) ^ 4

/-- The analytic evaluation of the second RHS term -/
noncomputable def analyticRHS2 (q : ℂ) : ℂ :=
  49 * q * (eulerPentagonalInfiniteProduct (q ^ 7)) ^ 7 /
          (eulerPentagonalInfiniteProduct q) ^ 8

/-! ### Bridge lemmas -/

/-- The q-Pochhammer symbol (q;q)_∞ equals eulerPentagonalInfiniteProduct(q). -/
lemma qPochhammerInf_qq_eq_eulerPentagonal (q : ℂ) :
    RNotes.PartIII.Chapter06.Entry_6_3_1.qPochhammerInf q q = eulerPentagonalInfiniteProduct q := by
  rw [RNotes.PartIII.Chapter06.Entry_6_3_1.qPochhammerInf, eulerPentagonalInfiniteProduct]
  congr 1
  ext n
  simp [eulerPentagonalProductFactor]
  ring

/-- analyticRHS1 equals the modSevenRHS₁ from Entry_6_3_1. -/
lemma analyticRHS1_eq_modSevenRHS₁ (q : ℂ) :
    analyticRHS1 q = RNotes.PartIII.Chapter06.Entry_6_3_1.modSevenRHS₁ q := by
  simp [analyticRHS1, RNotes.PartIII.Chapter06.Entry_6_3_1.modSevenRHS₁]
  <;>
  rw [qPochhammerInf_qq_eq_eulerPentagonal, qPochhammerInf_qq_eq_eulerPentagonal]

/-- analyticRHS2 equals the modSevenRHS₂ from Entry_6_3_1. -/
lemma analyticRHS2_eq_modSevenRHS₂ (q : ℂ) :
    analyticRHS2 q = RNotes.PartIII.Chapter06.Entry_6_3_1.modSevenRHS₂ q := by
  simp [analyticRHS2, RNotes.PartIII.Chapter06.Entry_6_3_1.modSevenRHS₂]
  <;>
  rw [qPochhammerInf_qq_eq_eulerPentagonal, qPochhammerInf_qq_eq_eulerPentagonal]

/-! ### HasSum lemmas for expand -/

/--
HasSum for expand 7 qPochInfPS at q equals eulerPentagonalInfiniteProduct (q^7).
-/
lemma hasSum_expand7_qPochInfPS (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n => (PowerSeries.expand 7 (by decide) (qPochInfPS ℂ)).coeff n * q ^ n)
      (eulerPentagonalInfiniteProduct (q ^ 7)) := by
  have hq7 : ‖q ^ 7‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsum := hasSum_qPochInfPS (q ^ 7) hq7
  exact hasSum_expand_coeff_mul_pow (qPochInfPS ℂ) 7 (by decide) q
    (eulerPentagonalInfiniteProduct (q ^ 7)) hsum

/--
Absolute convergence for partitionGenFun at q.
-/
lemma summable_norm_partitionGenFun (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n => ‖(partitionGenFun ℂ).coeff n * q ^ n‖ := by
  exact (hasSum_partitionGenFun q hq).summable.norm

/--
Absolute convergence for expand 7 qPochInfPS at q.
-/
lemma summable_norm_expand7_qPochInfPS (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n => ‖(PowerSeries.expand 7 (by decide) (qPochInfPS ℂ)).coeff n * q ^ n‖ := by
  exact (hasSum_expand7_qPochInfPS q hq).summable.norm

/-! ### HasSum lemmas for RHS terms -/

/--
HasSum for formalRHS1 at q.
-/
lemma hasSum_formalRHS1 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n => (formalRHS1).coeff n * q ^ n) (analyticRHS1 q) := by
  let expand7 := PowerSeries.expand 7 (by decide) (qPochInfPS ℂ)
  -- Get HasSum for expand7 at q
  have hexpand7 := hasSum_expand7_qPochInfPS q hq
  have hexpand7norm := summable_norm_expand7_qPochInfPS q hq
  -- Get HasSum for expand7^3
  have hexpand7_3_full := hasSum_coeff_pow_of_hasSum_full expand7 q
    (eulerPentagonalInfiniteProduct (q ^ 7)) 3 hexpand7 hexpand7norm
  rcases hexpand7_3_full with ⟨hexpand7_3, hexpand7_3norm⟩
  -- Get HasSum for partitionGenFun
  have hpart := hasSum_partitionGenFun q hq
  have hpartnorm := summable_norm_partitionGenFun q hq
  -- Get HasSum for partitionGenFun^4
  have hpart_4_full := hasSum_coeff_pow_of_hasSum_full (partitionGenFun ℂ) q
    (1 / eulerPentagonalInfiniteProduct q) 4 hpart hpartnorm
  rcases hpart_4_full with ⟨hpart_4, hpart_4norm⟩
  -- Get HasSum for the product
  have hprod := hasSum_coeff_mul_of_hasSum (expand7 ^ 3) (partitionGenFun ℂ ^ 4) q
    ((eulerPentagonalInfiniteProduct (q ^ 7)) ^ 3) ((1 / eulerPentagonalInfiniteProduct q) ^ 4)
    hexpand7_3 hpart_4 hexpand7_3norm hpart_4norm
  -- Multiply by 7
  have hprod7 : HasSum (fun n => 7 * ((expand7 ^ 3 * partitionGenFun ℂ ^ 4).coeff n * q ^ n))
      (7 * ((eulerPentagonalInfiniteProduct (q ^ 7)) ^ 3 * (1 / eulerPentagonalInfiniteProduct q) ^ 4)) := by
    apply HasSum.mul_left
    exact hprod
  -- Show that the value matches analyticRHS1
  have hval : 7 * ((eulerPentagonalInfiniteProduct (q ^ 7)) ^ 3 * (1 / eulerPentagonalInfiniteProduct q) ^ 4) = analyticRHS1 q := by
    simp [analyticRHS1, one_div]
    <;> ring_nf
  rw [hval] at hprod7
  -- Show that formalRHS1 = 7 * (expand7^3 * partitionGenFun^4)
  have hformal : formalRHS1 = 7 * (expand7 ^ 3 * partitionGenFun ℂ ^ 4) := by
    simp [formalRHS1, expand7, mul_assoc]
  -- Use congr_arg coeff with the equality formalRHS1 = 7 * (expand7^3 * partitionGenFun^4)
  have hcoeff : ∀ n, (formalRHS1).coeff n * q ^ n = 7 * ((expand7 ^ 3 * partitionGenFun ℂ ^ 4).coeff n * q ^ n) := by
    intro n
    rw [hformal]
    -- 7 * P in PowerSeries is (C 7) * P, so coeff n (7 * P) = coeff n (C 7 * P) = 7 * coeff n P
    have h7 : (7 : ℂ⟦X⟧) = C 7 := by
      unfold C
      rfl
    rw [h7]
    rw [PowerSeries.coeff_C_mul]
    <;> ring_nf
  -- Use HasSum.congr_fun to change the function
  have hcongr : HasSum (fun n => (formalRHS1).coeff n * q ^ n) (analyticRHS1 q) := by
    apply HasSum.congr_fun hprod7
    exact hcoeff
  exact hcongr

/-! ### X-shift lemmas for power series -/

/--
If P has HasSum at q with sum p, then X * P has HasSum at q with sum q * p.
-/
private theorem hasSum_X_mul_coeff (P : PowerSeries ℂ) (q p : ℂ)
    (hP : HasSum (fun n : ℕ => P.coeff n * q ^ n) p) :
    HasSum (fun n : ℕ => (X * P).coeff n * q ^ n) (q * p) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, coeff_zero_X_mul, zero_mul, sub_zero]
  have : (fun n : ℕ => (X * P).coeff (n + 1) * q ^ (n + 1)) =
      fun n => q * (P.coeff n * q ^ n) := by
    funext n; rw [coeff_succ_X_mul, pow_succ]; ring
  rw [this]
  exact hP.mul_left q

/--
If P has summable norms at q, then X * P has summable norms at q.
-/
private theorem summable_norm_X_mul_coeff (P : PowerSeries ℂ) (q : ℂ)
    (hP : Summable (fun n : ℕ => ‖P.coeff n * q ^ n‖)) :
    Summable (fun n : ℕ => ‖(X * P).coeff n * q ^ n‖) := by
  rw [← summable_nat_add_iff 1]
  have : (fun n : ℕ => ‖(X * P).coeff (n + 1) * q ^ (n + 1)‖) =
      fun n => ‖q‖ * ‖P.coeff n * q ^ n‖ := by
    funext n; rw [coeff_succ_X_mul, pow_succ, ← norm_mul]; ring_nf
  rw [this]
  exact hP.mul_left _

/-! ### HasSum for formalRHS2 -/

/--
HasSum for formalRHS2 at q.
formalRHS2 = 49 * X * (expand 7 qPochInfPS)^7 * partitionGenFun^8
-/
lemma hasSum_formalRHS2 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n => (formalRHS2).coeff n * q ^ n) (analyticRHS2 q) := by
  let expand7 := PowerSeries.expand 7 (by decide) (qPochInfPS ℂ)
  -- Get HasSum for expand7 at q
  have hexpand7 := hasSum_expand7_qPochInfPS q hq
  have hexpand7norm := summable_norm_expand7_qPochInfPS q hq
  -- Get HasSum for expand7^7
  have hexpand7_7_full := hasSum_coeff_pow_of_hasSum_full expand7 q
    (eulerPentagonalInfiniteProduct (q ^ 7)) 7 hexpand7 hexpand7norm
  rcases hexpand7_7_full with ⟨hexpand7_7, hexpand7_7norm⟩
  -- Get HasSum for partitionGenFun
  have hpart := hasSum_partitionGenFun q hq
  have hpartnorm := summable_norm_partitionGenFun q hq
  -- Get HasSum for partitionGenFun^8
  have hpart_8_full := hasSum_coeff_pow_of_hasSum_full (partitionGenFun ℂ) q
    (1 / eulerPentagonalInfiniteProduct q) 8 hpart hpartnorm
  rcases hpart_8_full with ⟨hpart_8, hpart_8norm⟩
  -- Get HasSum for the product expand7^7 * partitionGenFun^8
  have hprod := hasSum_coeff_mul_of_hasSum (expand7 ^ 7) (partitionGenFun ℂ ^ 8) q
    ((eulerPentagonalInfiniteProduct (q ^ 7)) ^ 7) ((1 / eulerPentagonalInfiniteProduct q) ^ 8)
    hexpand7_7 hpart_8 hexpand7_7norm hpart_8norm
  -- Multiply by 49
  have hprod49 : HasSum (fun n => 49 * ((expand7 ^ 7 * partitionGenFun ℂ ^ 8).coeff n * q ^ n))
      (49 * ((eulerPentagonalInfiniteProduct (q ^ 7)) ^ 7 * (1 / eulerPentagonalInfiniteProduct q) ^ 8)) := by
    apply HasSum.mul_left
    exact hprod
  -- Multiply by X (shifts coefficients by 1, multiplies sum by q)
  have hprodX : HasSum (fun n => (X * (expand7 ^ 7 * partitionGenFun ℂ ^ 8)).coeff n * q ^ n)
      (q * ((eulerPentagonalInfiniteProduct (q ^ 7)) ^ 7 * (1 / eulerPentagonalInfiniteProduct q) ^ 8)) := by
    apply hasSum_X_mul_coeff (expand7 ^ 7 * partitionGenFun ℂ ^ 8) q
      ((eulerPentagonalInfiniteProduct (q ^ 7)) ^ 7 * (1 / eulerPentagonalInfiniteProduct q) ^ 8)
    exact hprod
  -- Multiply by 49
  have hprod49X : HasSum (fun n => 49 * ((X * (expand7 ^ 7 * partitionGenFun ℂ ^ 8)).coeff n * q ^ n))
      (49 * (q * ((eulerPentagonalInfiniteProduct (q ^ 7)) ^ 7 * (1 / eulerPentagonalInfiniteProduct q) ^ 8))) := by
    apply HasSum.mul_left
    exact hprodX
  -- Show that the value matches analyticRHS2
  have hval : 49 * (q * ((eulerPentagonalInfiniteProduct (q ^ 7)) ^ 7 * (1 / eulerPentagonalInfiniteProduct q) ^ 8)) = analyticRHS2 q := by
    simp [analyticRHS2, one_div]
    <;> ring_nf
  rw [hval] at hprod49X
  -- Show that formalRHS2 = 49 * X * (expand7^7 * partitionGenFun^8)
  have hformal : formalRHS2 = 49 * (X * (expand7 ^ 7 * partitionGenFun ℂ ^ 8)) := by
    simp [formalRHS2, expand7, mul_assoc]
  -- Use coeff_C_mul: (49 * P).coeff n = 49 * P.coeff n
  have hcoeff : ∀ n, (formalRHS2).coeff n * q ^ n = 49 * ((X * (expand7 ^ 7 * partitionGenFun ℂ ^ 8)).coeff n * q ^ n) := by
    intro n
    rw [hformal]
    have h49 : (49 : ℂ⟦X⟧) = C 49 := by
      unfold C
      rfl
    rw [h49]
    rw [PowerSeries.coeff_C_mul]
    <;> ring_nf
  -- Use HasSum.congr_fun to change the function
  have hcongr : HasSum (fun n => (formalRHS2).coeff n * q ^ n) (analyticRHS2 q) := by
    apply HasSum.congr_fun hprod49X
    exact hcoeff
  exact hcongr

/-! ### The analytic bridge theorem -/

/--
The main analytic bridge theorem for Entry 6.3.1.

Given the formal power series identity, this theorem proves the analytic version
for |q| < 1, assuming the evaluation lemmas for RHS terms.
-/
theorem analytic_bridge
    (hformal : formalLHS = formalRHS)
    (q : ℂ)
    (hRHS1 : ∑' n, (formalRHS1).coeff n * q ^ n = analyticRHS1 q)
    (hRHS2 : ∑' n, (formalRHS2).coeff n * q ^ n = analyticRHS2 q)
    (hsum1 : Summable fun n => (formalRHS1).coeff n * q ^ n)
    (hsum2 : Summable fun n => (formalRHS2).coeff n * q ^ n) :
    ∑' n, (formalLHS).coeff n * q ^ n = analyticRHS1 q + analyticRHS2 q := by
  have hcoeff_add : ∑' n : ℕ, (formalRHS1 + formalRHS2).coeff n * q ^ n =
      ∑' n : ℕ, (formalRHS1).coeff n * q ^ n + ∑' n : ℕ, (formalRHS2).coeff n * q ^ n := by
    rw [← Summable.tsum_add hsum1 hsum2]
    congr 1
    ext n
    simp only [PowerSeries.coeff, map_add]
    rw [add_mul]
  have hLHS_sum : ∑' n, (formalLHS).coeff n * q ^ n = ∑' n, (formalRHS).coeff n * q ^ n := by
    rw [hformal]
  have hRHS_sum : ∑' n, (formalRHS).coeff n * q ^ n =
      ∑' n, (formalRHS1 + formalRHS2).coeff n * q ^ n := by
    rfl
  calc
    ∑' n, (formalLHS).coeff n * q ^ n = ∑' n, (formalRHS).coeff n * q ^ n := hLHS_sum
    _ = ∑' n, (formalRHS1 + formalRHS2).coeff n * q ^ n := by rw [hRHS_sum]
    _ = ∑' n, (formalRHS1).coeff n * q ^ n + ∑' n, (formalRHS2).coeff n * q ^ n := by rw [hcoeff_add]
    _ = analyticRHS1 q + analyticRHS2 q := by rw [hRHS1, hRHS2]

/-! ### The final analytic bridge without hypotheses -/

/--
The main analytic bridge theorem for Entry 6.3.1 without hypotheses.

Given the formal power series identity and |q| < 1, this theorem proves
the analytic version directly using the HasSum lemmas for RHS terms.
-/
theorem entry_6_3_1_of_formal
    (hformal : formalLHS = formalRHS)
    (q : ℂ)
    (hq : ‖q‖ < 1) :
    ∑' n, (formalLHS).coeff n * q ^ n = analyticRHS1 q + analyticRHS2 q := by
  -- Get HasSum for RHS1 and RHS2
  have hRHS1_hasSum := hasSum_formalRHS1 q hq
  have hRHS2_hasSum := hasSum_formalRHS2 q hq
  -- Get Summable for RHS1 and RHS2
  have hsum1 : Summable fun n => (formalRHS1).coeff n * q ^ n := hRHS1_hasSum.summable
  have hsum2 : Summable fun n => (formalRHS2).coeff n * q ^ n := hRHS2_hasSum.summable
  -- Get tsum_eq from HasSum
  have hRHS1_tsum : ∑' n, (formalRHS1).coeff n * q ^ n = analyticRHS1 q := by
    exact hRHS1_hasSum.tsum_eq
  have hRHS2_tsum : ∑' n, (formalRHS2).coeff n * q ^ n = analyticRHS2 q := by
    exact hRHS2_hasSum.tsum_eq
  -- Use analytic_bridge
  exact analytic_bridge hformal q hRHS1_tsum hRHS2_tsum hsum1 hsum2

end RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic


