-- Prove2me | Definitions.hex_8a.hex_60.Def_DSubmissionAdaptiveNativeAdaptivePreparedOrdinaryBudget2
-- name    : DSubmissionAdaptiveNativeAdaptivePreparedOrdinaryBudget2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T11:59:08.523172+00:00
-- url     : https://prove2.me/theorems/8a60b7c3-e504-53b3-b1be-bc57e5d77700
-- title:
--   D module Submission.AdaptiveNative.AdaptivePreparedOrdinaryBudget
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_1c.hex_c9.Def_DSubmissionAdaptiveNativeAdaptivePreparedStepRAM
import Definitions.hex_a1.hex_c0.Def_DSubmissionAdaptiveNativeLinearMiddleWidthPlanRAM2
import Definitions.hex_71.hex_65.Def_DSubmissionAdaptiveNativeRectangleOrdinaryLedger2

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Ordinary work at the selected width

Charge the full flat scheduler, trailing butterflies, entry toll and
one-time preparation. All complete and partial middle banks pay their
allocated physical volume. Their aggregate padding is at most a factor
two, so both the scheduler and the recursive width invoice use the same
parent volume.
-/

namespace AdaptiveDFT.AdaptivePreparedOrdinaryBudget
open Finset Filter
open AdaptiveRootFreeDriver (scale entryToll)
open LinearMiddleWidthPlanRAM
open FlatMiddleSchedulerRAM (chunks capacity)
open AdaptiveWalshRecurrence (squareRootEnvelope)
noncomputable section

/-- The ordinary factor of the checked rectangle-incidence calculation. -/
def factor (k : ℕ) : ℝ := (2:ℝ)^(L k)+(3:ℝ)^(L k)*(1+(L k:ℝ)*b k)^2

theorem factor_one (k : ℕ) : 1 ≤ factor k := by
  unfold factor
  exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (le_add_of_nonneg_right (by positivity))

theorem scheduler_toll (k : ℕ) :
    ((9000*(2^k+1)+96*(2^k+1)*(tail k+1)+86+entryToll k : ℕ) : ℝ) ≤
      33000*scale k := by
  let N := (2:ℝ)^k
  let S := Real.sqrt ((k:ℝ)+1)
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hS : 1 ≤ S := by
    dsimp only [S]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (le_add_of_nonneg_left (Nat.cast_nonneg k) : (1:ℝ) ≤ (k:ℝ)+1)
  have hT := tail_real k
  change (tail k : ℝ) ≤ 74*S at hT
  have h0 : 9060*(N+1)+89 ≤ (18209:ℝ)*N := by linarith
  have h1 : (18209:ℝ)*N ≤ 18209*N*S := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hS
      (show 0 ≤ (18209:ℝ)*N by positivity)
  have h2 : 96*(N+1)*((tail k:ℝ)+1) ≤ (14400:ℝ)*N*S := by
    calc
      _ ≤ 96*(2*N)*(75*S) := by gcongr <;> linarith
      _ = _ := by ring
  unfold entryToll scale
  push_cast
  change (9000:ℝ)*(N+1)+96*(N+1)*((tail k:ℝ)+1)+86+(60*(N+1)+3) ≤ 33000*(N*S)
  nlinarith only [h0,h1,h2,mul_nonneg (show 0≤N by linarith) (show 0≤S by linarith)]

theorem chunks_fit (B S : ℕ) (h : B≤S) :
    chunks B S*B ≤ 2*S := by
  have hb := Nat.div_mul_le_self (S-1) B
  unfold chunks
  rw [Nat.succ_mul]
  omega

/-- The actual number of padded banks, times one padded bank volume,
fits in twice the parent cells. -/
theorem charged_volume (k : ℕ) (hf : 0<f k) :
    (groups k*chunks (B k) (slots k))*(W k*B k*volume k) ≤ 2*2^k := by
  have h := chunks_fit (B k) (slots k) (slots_fit k).1
  have ht := (scheduled_split k hf).1
  unfold capacity at ht
  calc
    _ = (groups k*W k*volume k)*(chunks (B k) (slots k)*B k) := by ring
    _ ≤ (groups k*W k*volume k)*(2*slots k) := Nat.mul_le_mul_left _ h
    _ = 2*(groups k*(W k*slots k*volume k)) := by ring
    _ = _ := by rw [ht]

theorem bank_sum (k : ℕ) (hf : 0<f k) (bank : ℕ → ℕ → ℕ) (C : ℝ) (hC : 0≤C)
    (hbank : ∀ i<groups k, ∀ j<chunks (B k) (slots k),
      (bank i j : ℝ) ≤ C*factor k*((W k:ℝ)*B k*volume k*Real.sqrt ((k:ℝ)+1))) :
    ((∑ i ∈ range (groups k), ∑ j ∈ range (chunks (B k) (slots k)), bank i j : ℕ) : ℝ)
      ≤ (2*C)*factor k*scale k := by
  let M : ℝ := C * factor k * ((W k:ℝ)*B k*volume k*Real.sqrt ((k:ℝ)+1))
  have h := charged_volume k hf
  have hV : ((groups k:ℝ)*chunks (B k) (slots k))*((W k:ℝ)*B k*volume k) ≤ 2*((2^k:ℕ):ℝ) := by
    exact_mod_cast h
  have hF := factor_one k
  push_cast
  calc
    _ ≤ ∑ _i ∈ range (groups k), ∑ _j ∈ range (chunks (B k) (slots k)), M :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => hbank i (mem_range.mp hi) j (mem_range.mp hj)
    _ = (C*factor k*Real.sqrt ((k:ℝ)+1))*
        (((groups k:ℝ)*chunks (B k) (slots k))*((W k:ℝ)*B k*volume k)) := by
      simp only [sum_const,card_range,nsmul_eq_mul,M]
      ring
    _ ≤ (C*factor k*Real.sqrt ((k:ℝ)+1))*(2*((2^k:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    _ = _ := by unfold scale; ring

/-- Compose an ordinary bound for emitted per-bank traversal work and
one per-width plan with the exact work expression of the width-only
scheduler. The dispatch and entry toll are included in the original
5/8 coefficient. -/
theorem eventually_ordinary (prepare : ℕ → ℕ) (bank : ℕ → ℕ → ℕ → ℕ)
    (CP CB : ℝ) (hCP : 0≤CP) (hCB : 0≤CB)
    (hp : ∀ᶠ k : ℕ in atTop, (prepare k : ℝ) ≤ CP*factor k*scale k)
    (hb : ∀ᶠ k : ℕ in atTop, ∀ i<groups k, ∀ j<chunks (B k) (slots k),
      (bank k i j : ℝ) ≤ CB*factor k*((W k:ℝ)*B k*volume k*Real.sqrt ((k:ℝ)+1))) :
    ∀ᶠ k : ℕ in atTop,
      ((AdaptivePreparedStepRAM.ordinary (prepare k) k (tail k) (B k) (slots k)
          (groups k) (bank k)+6+entryToll k : ℕ) : ℝ) ≤ scale k * squareRootEnvelope (5/8) k := by
  have hC : 0 ≤ CP+2*CB+33000 := by positivity
  filter_upwards [hp,hb,eventually_ge_atTop 10800,RectangleOrdinaryLedger.ordinary_exp_budget _ hC]
    with k hP hB hk hI
  have hf := ((active_iff k).mp (active_large hk)).2
  have ht := scheduler_toll k
  have hsum := bank_sum k hf (bank k) CB hCB hB
  have hs : 0 ≤ scale k := (AdaptiveRootFreeDriver.scale_pos _).le
  have hlinear : 33000*scale k ≤ 33000*factor k*scale k := by
    have hh := mul_le_mul_of_nonneg_right (factor_one k) (show 0≤33000*scale k by positivity)
    linarith only [hh]
  change (CP+2*CB+33000)*factor k ≤ squareRootEnvelope (5/8) k at hI
  apply le_trans _ (mul_le_mul_of_nonneg_left hI hs)
  unfold AdaptivePreparedStepRAM.ordinary
  push_cast at ht hsum ⊢
  nlinarith only [hP,ht,hsum,hlinear]

end
end AdaptiveDFT.AdaptivePreparedOrdinaryBudget


