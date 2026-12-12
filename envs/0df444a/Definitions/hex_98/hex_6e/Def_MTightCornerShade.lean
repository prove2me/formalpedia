-- Prove2me | Definitions.hex_98.hex_6e.Def_MTightCornerShade
-- name    : MTightCornerShade
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:48:38.84724+00:00
-- url     : https://prove2.me/theorems/986e9508-2501-50f3-a7d7-a61ff1c35acf
-- title:
--   Matroid prophet module Submission.TightCorner.Shade
-- statement:
--   Module `Submission.TightCorner.Shade` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/Shade.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_b0.hex_39.Def_MTightCornerGhostLaw
import Definitions.hex_58.hex_b8.Def_MTightCornerLogInterval

/-!
Only the proof is reweighted. On benchmark labels the analytical density
marginal is `shade`, strictly smaller than the operational `rho`. The log
likelihood ratio has a negative mean of magnitude at most `toll` per label.
-/
namespace TightCorner.Shade
open Finset OAI.MatroidProphet
noncomputable section
variable {k : ℕ}

private theorem log_box (x : ℚ) (hx : 1 < x) :
    let z := (x-1)/(x+1)
    (logPartial z 8 : ℝ) ≤ Real.log (x : ℝ) ∧
    Real.log (x : ℝ) ≤ ((logPartial z 8 + logTail z 8 : ℚ) : ℝ) := by
  intro z
  have hp : 0 < x + 1 := by linarith
  have h0 : 0 ≤ z := div_nonneg (by linarith) hp.le
  have h1 : z < 1 := (div_lt_one hp).mpr (by linarith)
  have he : (1+(z : ℝ))/(1-(z : ℝ)) = (x : ℝ) := by
    have hx' : (1 : ℝ) < x := by exact_mod_cast hx
    have hh : 0 < (x : ℝ) + 1 := by linarith
    unfold z; push_cast; field_simp; ring
  simpa only [he] using atanh_interval z h0 h1 8

private theorem kl_bound :
    (rho : ℝ) * Real.log ((rho : ℝ)/shade) - (1-(rho : ℝ)) * Real.log ((1-(shade : ℝ))/(1-rho)) ≤ (toll : ℝ) := by
  let x := rho/shade
  let y := (1-shade)/(1-rho)
  have hx := (log_box x (by decide +kernel)).2
  have hy := (log_box y (by decide +kernel)).1
  have h : rho * (logPartial ((x-1)/(x+1)) 8 + logTail ((x-1)/(x+1)) 8) -
      (1-rho)*logPartial ((y-1)/(y+1)) 8 ≤ toll := by decide +kernel
  rw [← Rat.cast_div,← Rat.cast_one,← Rat.cast_sub,← Rat.cast_sub,← Rat.cast_div]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hx (by norm_num [rho]))
    (mul_le_mul_of_nonneg_left hy (by norm_num [rho]))).trans ?_
  exact_mod_cast h

theorem avg_prod {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] (f : ι → A → ℝ) :
    uniformAverage (fun b : ι → A => ∏ e, f e (b e)) = ∏ e, uniformAverage (f e) := by
  unfold uniformAverage
  rw [← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod, prod_div_distrib]

theorem avg_sum {ι A : Type*} [Fintype A] (S : Finset ι) (f : ι → A → ℝ) :
    uniformAverage (fun b => ∑ i ∈ S, f i b) = ∑ i ∈ S, uniformAverage (f i) := by
  unfold uniformAverage
  rw [sum_comm,sum_div]

private theorem avg_coord {A : Type*} [Fintype A] [Nonempty A] (e : Fin k) (f : A → ℝ) :
    uniformAverage (fun b : Fin k → A => f (b e)) = uniformAverage f := by
  have h := avg_prod (fun i : Fin k => fun a => if i = e then f a else 1)
  have he (i : Fin k) : uniformAverage (fun a => if i = e then f a else 1) =
      if i = e then uniformAverage f else 1 := by
    by_cases hi : i = e <;> simp [hi,uniformAverage_const]
  simpa only [he,prod_ite_eq',mem_univ,ite_true] using h

theorem avg_if {A : Type*} [Fintype A] [Nonempty A] (P : A → Prop) [DecidablePred P] (a b : ℝ) :
    uniformAverage (fun x => if P x then a else b) = localFrequency P * a + (1-localFrequency P) * b := by
  have he (x : A) : (if P x then a else b) = (if P x then a else 0) + (if ¬P x then b else 0) := by
    by_cases h : P x <;> simp [h]
  simp_rw [he]
  rw [uniformAverage_add,← localFrequency_complement]
  unfold uniformAverage localFrequency
  simp only [← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_subtype]
  ring

def localWt (a : Fin 8 → Bool) : ℝ :=
  if recordBitCode a < 131 then (shade : ℝ)/rho else (1-(shade : ℝ))/(1-rho)

theorem local_pos (a : Fin 8 → Bool) : 0 < localWt a := by
  unfold localWt; split <;> norm_num [shade,rho]

theorem avg_bits (f : Prop → ℝ) :
    uniformAverage (fun a : Fin 8 → Bool => f (recordBitCode a < 131)) =
      (rho : ℝ) * f True + (1-rho) * f False := by
  have he (a : Fin 8 → Bool) : f (recordBitCode a < 131) =
      if recordBitCode a < 131 then f True else f False := by by_cases ha : recordBitCode a < 131 <;> simp [ha]
  simp_rw [he]
  rw [avg_if,threshold_frequency 8 131 (by norm_num)]
  norm_num [rho]

theorem avg_local : uniformAverage localWt = 1 := by
  unfold localWt
  rw [avg_if,threshold_frequency 8 131 (by norm_num)]
  norm_num [rho,shade]

private theorem local_log : -(toll : ℝ) ≤ uniformAverage (fun a => Real.log (localWt a)) := by
  have ht : Real.log ((shade : ℝ)/rho) = -Real.log ((rho : ℝ)/shade) := by
    rw [← Real.log_inv,inv_div]
  unfold localWt
  simp_rw [apply_ite Real.log]
  rw [avg_if,threshold_frequency 8 131 (by norm_num),show ((131 : ℕ) : ℝ)/2^8 = (rho : ℝ) by norm_num [rho],ht]
  linarith only [kl_bound]

def wt (Y : Finset (Fin k)) (b : Fin k → ChenDCSeed) := ∏ i ∈ Y, localWt (b i).1

theorem wt_pos (Y : Finset (Fin k)) (b : Fin k → ChenDCSeed) : 0 < wt Y b :=
  prod_pos fun _ _ => local_pos _

theorem wt_average (Y : Finset (Fin k)) : uniformAverage (wt Y) = 1 := by
  have h := avg_prod (fun i : Fin k => fun a : ChenDCSeed => if i ∈ Y then localWt a.1 else 1)
  have he (i : Fin k) : uniformAverage (fun a : ChenDCSeed => if i ∈ Y then localWt a.1 else 1) = 1 := by
    by_cases hi : i ∈ Y
    · rw [uniformAverage_prod_left']; simp only [hi,ite_true,uniformAverage_const,avg_local]
    · simp [hi,uniformAverage_const]
  unfold wt; simpa only [prod_ite_mem_eq,he,prod_const_one] using h

theorem wt_log (Y : Finset (Fin k)) : -(toll : ℝ) * Y.card ≤ uniformAverage (fun b => Real.log (wt Y b)) := by
  have he (b : Fin k → ChenDCSeed) : Real.log (wt Y b) = ∑ i ∈ Y, Real.log (localWt (b i).1) :=
    Real.log_prod (fun _ _ => (local_pos _).ne')
  simp_rw [he]
  rw [avg_sum Y (fun i (b : Fin k → ChenDCSeed) => Real.log (localWt (b i).1))]
  have h : -(toll : ℝ) * Y.card = ∑ _i ∈ Y, -(toll : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [h]
  apply sum_le_sum
  intro i _
  rw [avg_coord i (fun a : ChenDCSeed => Real.log (localWt a.1)),uniformAverage_prod_left']
  simpa only [uniformAverage_const] using local_log

end
end TightCorner.Shade


