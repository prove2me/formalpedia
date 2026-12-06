-- Prove2me | Definitions.hex_33.hex_63.Def_RNotesQseries_Pending_RR_TaylorBridge
-- name    : RNotesQseries_Pending_RR_TaylorBridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:33:35.062919+00:00
-- url     : https://prove2.me/theorems/3363a1f2-642e-5965-a30e-51b2cdb3edf8
-- title:
--   q-series library module Pending.RR_TaylorBridge (rnote support copy)
-- statement:
--   Support module `Pending.RR_TaylorBridge` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 6 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.RR_TaylorBridge of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_62.hex_70.Def_RNotesQseries_Pending_RR_AnalyticProof
import Definitions.hex_2e.hex_3d.Def_RNotesQseries_Pending_RR_AnalyticProof_H
import Definitions.hex_1b.hex_2b.Def_RNotesQseries_Pending_RogersRamanujan_FormalPS
import Definitions.hex_5f.hex_14.Def_RNotesQseries_Chapter19_JacobiTripleSignChar
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Rogers-Ramanujan Taylor bridge

This file records the Taylor-coefficient bridge currently needed for the
`G`-side Rogers-Ramanujan formal series.  The main theorem identifies every
Taylor coefficient of `q ↦ rrJInf 1 q` at zero with the corresponding
coefficient of the complexified formal series `rrGPS`.
-/

namespace RNotesQseries
namespace Pending
namespace RRTaylorBridge

open Asymptotics Filter Topology
open scoped ENNReal

open RNotesQseries.PartII.Ch07
open RNotesQseries.PartIV.Ch19
open RNotesQseries.PartI.Ch04
open RNotesQseries.Pending.RRAnalyticProof
open RNotesQseries.Pending.RogersRamanujanFormalPS
open RNotesQseries.Pending.JTPFormalPSPentagonal

noncomputable def qPochInfFMLS : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (qPochInfPS ℂ).coeff n)

theorem one_le_qPochInfFMLS_radius :
    (1 : ENNReal) ≤ qPochInfFMLS.radius := by
  rw [show (1 : ENNReal) = ((1 : NNReal) : ENNReal) by simp]
  apply ENNReal.le_of_forall_nnreal_lt
  intro s hs
  rw [ENNReal.coe_lt_coe] at hs
  have hs_norm : ‖((s : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
    exact_mod_cast hs
  have hsum :
      Summable (fun n : ℕ => (qPochInfPS ℂ).coeff n * (((s : ℝ) : ℂ)) ^ n) := by
    refine (RNotesQseries.PartIV.Ch19.summable_pentagonalSign_mul_pow
      ((s : ℝ) : ℂ) hs_norm).congr ?_
    intro n
    rw [coeff_qPochInfPS_eq_pentagonalSign]
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  have hsum_norm := hsum.norm
  have h_eq :
      (fun n : ℕ => ‖qPochInfFMLS n‖ * (s : ℝ) ^ n) =
        (fun n : ℕ => ‖(qPochInfPS ℂ).coeff n * (((s : ℝ) : ℂ)) ^ n‖) := by
    funext n
    rw [qPochInfFMLS, FormalMultilinearSeries.ofScalars_norm]
    rw [norm_mul, norm_pow]
    congr 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
  rw [h_eq]
  exact hsum_norm

theorem hasFPowerSeriesOnBall_eulerPentagonalInfiniteProduct :
    HasFPowerSeriesOnBall eulerPentagonalInfiniteProduct qPochInfFMLS 0 1 := by
  refine ⟨one_le_qPochInfFMLS_radius, by positivity, ?_⟩
  intro y hy
  rw [zero_add]
  have hy_norm : ‖y‖ < 1 := by
    have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := by simp
    have h_ball : y ∈ Metric.ball (0 : ℂ) 1 := by
      rw [h1, Metric.emetric_ball] at hy
      exact hy
    have hdist : dist y (0 : ℂ) < 1 := Metric.mem_ball.mp h_ball
    rwa [dist_zero_right] at hdist
  have hsum :
      Summable (fun n : ℕ => (qPochInfPS ℂ).coeff n * y ^ n) := by
    refine (RNotesQseries.PartIV.Ch19.summable_pentagonalSign_mul_pow y hy_norm).congr ?_
    intro n
    rw [coeff_qPochInfPS_eq_pentagonalSign]
  have h_eval :=
    RNotesQseries.PartIV.Ch19.eulerPentagonalInfiniteProduct_eq_tsum_qPochInfPS_coeff
      y hy_norm
  rw [h_eval]
  convert hsum.hasSum using 1 <;> try rfl
  funext n
  rw [qPochInfFMLS, FormalMultilinearSeries.ofScalars_apply_eq]
  rw [smul_eq_mul]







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

private noncomputable def multiplesEquiv (d : ℕ) (hd : 0 < d) :
    ℕ ≃ {k : ℕ // d ∣ k} where
  toFun m := ⟨d * m, ⟨m, rfl⟩⟩
  invFun k := k.1 / d
  left_inv m := Nat.mul_div_right m hd
  right_inv k := by
    ext
    change d * (k.1 / d) = k.1
    rw [mul_comm, Nat.div_mul_cancel k.2]































































/-! ## H-side Taylor bridge -/

























end RRTaylorBridge
end Pending
end RNotesQseries


