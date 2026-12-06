-- Prove2me | Definitions.hex_92.hex_1f.Def_RNotesQseries_Pending_Chapter16_MBI
-- name    : RNotesQseries_Pending_Chapter16_MBI
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:34:27.771958+00:00
-- url     : https://prove2.me/theorems/921f120f-558e-5cb2-b334-161c2ab2b5af
-- title:
--   q-series library module Pending.Chapter16_MBI (rnote support copy)
-- statement:
--   Support module `Pending.Chapter16_MBI` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 15 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.Chapter16_MBI of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_6a.hex_2e.Def_RNotesQseries_Pending_RamanujanQuinticJTP
import Definitions.hex_33.hex_63.Def_RNotesQseries_Pending_RR_TaylorBridge
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Pending: Chan §16 Theorem 16.1 — the "Most Beautiful Identity"

Chan, *An Invitation to q-Series*, Theorem 16.1 (`for |q| < 1`):

  ∑_{n=0}^{∞} p(5n+4) q^n  =  5 · (q^5; q^5)_∞^5 / (q;q)_∞^6.

This file states Chan's identity in two forms:

1. **Analytic form** over `ℂ` (matching the book's hypothesis `|q| < 1`),
   in terms of `tsum` and `tprod`.
2. **Formal-power-series form** in `R⟦X⟧` (using Chapter19's
   `partitionGenFun R`, `qPochInfPS R`, and `PowerSeries.expand 5`).

The formal-power-series form is proved by importing the existing rational
quintic proof and transporting it through `ℤ`; the analytic form remains an
explicit honest stub.  This file lives in `Pending/` and is **NOT** imported
by `RNotesQseries.lean`, so the main repo's `0 sorry` property is
preserved.

When Chan's MBI is later proved in the actual `Chapter16.lean` file,
this `Pending/` stub should be deleted.
-/

namespace RNotesQseries
namespace Pending
namespace Ch16

open PowerSeries
open Filter Topology
open scoped ENNReal

open RNotesQseries.PartI.Ch04
open RNotesQseries.PartIV.Ch19
open RNotesQseries.Pending.RRTaylorBridge





private noncomputable def psFMLS (P : PowerSeries ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => P.coeff n)

private lemma psFMLS_apply_eq (P : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    psFMLS P n (fun _ : Fin n => z) = P.coeff n * z ^ n := by
  rw [psFMLS, FormalMultilinearSeries.ofScalars_apply_eq]
  rw [smul_eq_mul]

private lemma psFMLS_ext {P Q : PowerSeries ℂ}
    (h : psFMLS P = psFMLS Q) : P = Q := by
  ext n
  have hcoeff := congrFun (congrArg FormalMultilinearSeries.coeff h) n
  simpa [psFMLS, FormalMultilinearSeries.coeff_ofScalars] using hcoeff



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

private lemma summable_norm_coeff_of_apply
    (P : PowerSeries ℂ) {z : ℂ}
    (hz : z ∈ EMetric.ball (0 : ℂ) (psFMLS P).radius) :
    Summable fun n : ℕ => ‖P.coeff n * z ^ n‖ := by
  have h := (psFMLS P).summable_norm_apply hz
  convert h using 1
  ext n
  rw [psFMLS_apply_eq]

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

private lemma hasSum_coeff_mul_of_hasSum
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
  dsimp [f, g]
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

private lemma psFMLS_mul_radius_le
    {P Q : PowerSeries ℂ} {rP rQ : ENNReal}
    (hPr : rP ≤ (psFMLS P).radius)
    (hQr : rQ ≤ (psFMLS Q).radius) :
    min rP rQ ≤ (psFMLS (P * Q)).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro s hs
  have hsP : (s : ℝ≥0∞) < (psFMLS P).radius :=
    lt_of_lt_of_le (lt_of_lt_of_le hs (min_le_left _ _)) hPr
  have hsQ : (s : ℝ≥0∞) < (psFMLS Q).radius :=
    lt_of_lt_of_le (lt_of_lt_of_le hs (min_le_right _ _)) hQr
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

private lemma hasFPowerSeriesOnBall_mul_ps
    {f g : ℂ → ℂ} {P Q : PowerSeries ℂ} {rP rQ : ENNReal}
    (hP : HasFPowerSeriesOnBall f (psFMLS P) 0 rP)
    (hQ : HasFPowerSeriesOnBall g (psFMLS Q) 0 rQ) :
    HasFPowerSeriesOnBall (fun z => f z * g z) (psFMLS (P * Q)) 0 (min rP rQ) where
  r_le := psFMLS_mul_radius_le hP.r_le hQ.r_le
  r_pos := lt_min hP.r_pos hQ.r_pos
  hasSum := by
    intro z hz
    have hzP : z ∈ EMetric.ball (0 : ℂ) rP :=
      EMetric.ball_subset_ball (min_le_left _ _) hz
    have hzQ : z ∈ EMetric.ball (0 : ℂ) rQ :=
      EMetric.ball_subset_ball (min_le_right _ _) hz
    have hzP_rad : z ∈ EMetric.ball (0 : ℂ) (psFMLS P).radius :=
      EMetric.ball_subset_ball hP.r_le hzP
    have hzQ_rad : z ∈ EMetric.ball (0 : ℂ) (psFMLS Q).radius :=
      EMetric.ball_subset_ball hQ.r_le hzQ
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

private lemma hasFPowerSeriesAt_mul_ps
    {f g : ℂ → ℂ} {P Q : PowerSeries ℂ}
    (hP : HasFPowerSeriesAt f (psFMLS P) 0)
    (hQ : HasFPowerSeriesAt g (psFMLS Q) 0) :
    HasFPowerSeriesAt (fun z => f z * g z) (psFMLS (P * Q)) 0 := by
  rcases hP with ⟨rP, hP⟩
  rcases hQ with ⟨rQ, hQ⟩
  exact ⟨min rP rQ, hasFPowerSeriesOnBall_mul_ps hP hQ⟩



private lemma norm_lt_one_of_mem_emetric_unit_ball {q : ℂ}
    (hq : q ∈ EMetric.ball (0 : ℂ) (1 : ENNReal)) :
    ‖q‖ < 1 := by
  have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := by simp
  have h_ball : q ∈ Metric.ball (0 : ℂ) 1 := by
    dsimp [EMetric.ball] at hq
    rw [h1, Metric.eball_ofReal] at hq
    exact hq
  have hdist : dist q (0 : ℂ) < 1 := Metric.mem_ball.mp h_ball
  rwa [dist_zero_right] at hdist

private theorem hasFPowerSeriesAt_euler :
    HasFPowerSeriesAt eulerPentagonalInfiniteProduct
      (psFMLS (qPochInfPS ℂ)) 0 := by
  have h : psFMLS (qPochInfPS ℂ) = qPochInfFMLS := rfl
  rw [h]
  exact ⟨1, hasFPowerSeriesOnBall_eulerPentagonalInfiniteProduct⟩

private noncomputable def multiplesEquiv (d : ℕ) (hd : 0 < d) :
    ℕ ≃ {k : ℕ // d ∣ k} where
  toFun m := ⟨d * m, ⟨m, rfl⟩⟩
  invFun k := k.1 / d
  left_inv m := Nat.mul_div_right m hd
  right_inv k := by
    ext
    change d * (k.1 / d) = k.1
    rw [mul_comm, Nat.div_mul_cancel k.2]

private lemma hasSum_expand_coeff_mul_pow
    (P : PowerSeries ℂ) (d : ℕ) (hd : d ≠ 0) (z a : ℂ)
    (h : HasSum (fun n : ℕ => P.coeff n * (z ^ d) ^ n) a) :
    HasSum (fun k : ℕ => (PowerSeries.expand d hd P).coeff k * z ^ k) a := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let f : ℕ → ℂ := fun k => (PowerSeries.expand d hd P).coeff k * z ^ k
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





private lemma analyticAt_euler_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ eulerPentagonalInfiniteProduct z := by
  have hzmet : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzmem : z ∈ EMetric.ball (0 : ℂ) (1 : ENNReal) := by
    have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := by simp
    dsimp [EMetric.ball]
    rw [h1, Metric.eball_ofReal]
    exact hzmet
  exact hasFPowerSeriesOnBall_eulerPentagonalInfiniteProduct.analyticAt_of_mem hzmem













































end Ch16
end Pending
end RNotesQseries


