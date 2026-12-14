-- Prove2me | Definitions.hex_41.hex_9c.Def_DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope
-- name    : DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T03:32:41.283274+00:00
-- url     : https://prove2.me/theorems/419c9221-84da-5176-8298-1f34006afe3f
-- title:
--   D module Submission.AdaptiveNative.LinearMiddleOptimalEnvelope
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4e.hex_b2.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeKernelRAM
import Definitions.hex_1c.hex_fb.Def_DSubmissionAdaptiveNativeLinearMiddleEnvelope

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Arbitrarily narrow coefficient margins for the verified program
Proof-only generalizations of the existing fixed-margin theorems.
No changes to the actual planner, callback list, cutoff, or solver.
The estimates apply to the emitted callback list of that program. -/

namespace AdaptiveDFT.LinearMiddleEnvelope
open AdaptiveWalshRecurrence Filter
theorem axis_exp_budget_for {a : ℝ} (ha : 2 * Real.sqrt (Real.log 3 / 3) < a) (M : ℝ) (p : ℕ) :
    ∀ᶠ k in atTop,
      let m := linearQueryCount k
      M * (1 + logWidth k)^p *
        Real.exp ((linearLabelWidth m : ℝ) * Real.log 3 +
          (linearAlphabetBits m : ℝ) * Real.log 2 / 2) ≤ squareRootEnvelope a k := by
  filter_upwards [absorb ha (max 1 M * Real.exp 9) p] with k hk
  let x := logWidth k
  have hx : 0 ≤ x := logWidth_nonneg' k
  intro m
  have hb := Real.exp_le_exp.mpr (linearQuery_label_balance k)
  have hmain :
      Real.exp ((linearLabelWidth m : ℝ) * Real.log 3 +
          (linearAlphabetBits m : ℝ) * Real.log 2 / 2) ≤
        Real.exp 9 * squareRootEnvelope (2 * Real.sqrt (Real.log 3 / 3)) k := by
    unfold squareRootEnvelope
    rw [mul_comm (Real.exp 9), ← Real.exp_add]
    exact hb
  calc
    _ ≤ max 1 M * (1 + x)^p *
        Real.exp ((linearLabelWidth m : ℝ) * Real.log 3 +
          (linearAlphabetBits m : ℝ) * Real.log 2 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity)
    _ ≤ max 1 M * (1 + x)^p *
        (Real.exp 9 * squareRootEnvelope (2 * Real.sqrt (Real.log 3 / 3)) k) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring
    _ ≤ _ := hk


end AdaptiveDFT.LinearMiddleEnvelope

namespace AdaptiveDFT.RectangleAxisEnvelope
open GradeBankLedger AdaptiveWalshRecurrence Finset Filter OAI.PowerSaving
open LinearBundleRAM (childCount)
noncomputable section
theorem covering_axis_envelope_for {a : ℝ} (ha : 2 * Real.sqrt (Real.log 3 / 3) < a) : ∀ᶠ k in atTop,
    let m := linearQueryCount k
    8 * (coverFactor m:ℝ) * Real.sqrt (2*(linearMiddleDimension m:ℝ)) ≤ squareRootEnvelope a k := by
  filter_upwards [LinearMiddleEnvelope.axis_exp_budget_for ha (48*50^3) 3] with k hk
  intro m
  let L := linearLabelWidth m
  let b := linearAlphabetBits m
  let d := linearMiddleDimension m
  let P := 1+(L:ℝ)+(b:ℝ)
  let q := (2:ℝ)^b
  let T := (3:ℝ)^L
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hT : 0 ≤ T := by positivity
  have hdim : d ≤ (L+2)*2^b := by
    have hl := Nat.mul_le_mul_left L (Nat.sub_le (2^b) 2)
    have hp : 1 ≤ (2:ℕ)^b := Nat.one_le_pow _ _ (by decide)
    change 2+L*(2^b-2) ≤ _
    rw [Nat.add_mul]
    omega
  have hd : (d:ℝ) ≤ ((L:ℝ)+2)*q := by dsimp only [q]; exact_mod_cast hdim
  have hs : Real.sqrt (2*(d:ℝ)) ≤ 2*P*Real.sqrt q := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have hcoef : 2*((L:ℝ)+2) ≤ (2*P)^2 := by
      dsimp only [P]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) L, Nat.cast_nonneg (α:=ℝ) b, sq_nonneg (L:ℝ),
        sq_nonneg (b:ℝ),mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (Nat.cast_nonneg b)]
    have hsq := mul_le_mul_of_nonneg_right hcoef (zero_le_one.trans hq)
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hq)]
    nlinarith only [hd,hsq]
  have h2L : (2:ℕ)^(L-1) ≤ 3^L :=
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (Nat.pow_le_pow_left (by decide) _)
  have hinc : (coverFactor m:ℝ) ≤ 3*T*P^2 := by
    have h2r : ((2:ℕ)^(L-1):ℝ) ≤ T := by dsimp only [T]; exact_mod_cast h2L
    have hpoly : 1+(L:ℝ)*b ≤ P^2 := by
      dsimp only [P]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) L, Nat.cast_nonneg (α:=ℝ) b, sq_nonneg (L:ℝ),
        sq_nonneg (b:ℝ),mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (Nat.cast_nonneg b)]
    have hprod := mul_le_mul_of_nonneg_left hpoly hT
    have hpol1 : 1 ≤ P^2 := by
      dsimp only [P]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) L, Nat.cast_nonneg (α:=ℝ) b, sq_nonneg (L:ℝ),
        sq_nonneg (b:ℝ),mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (Nat.cast_nonneg b)]
    have hprod1 := mul_le_mul_of_nonneg_left hpol1 hT
    change ((2^(L-1)+2*(3^L*(1+L*b)):ℕ):ℝ) ≤ _
    push_cast at h2r ⊢
    dsimp only [T] at *
    nlinarith only [hprod,hprod1,h2r]
  have hlabel := label_size k
  change P ≤ 50*(1+logWidth k) at hlabel
  have hcube := pow_le_pow_left₀ hP hlabel 3
  have heq : T*Real.sqrt q = Real.exp ((L:ℝ)*Real.log 3 + (b:ℝ)*Real.log 2/2) := by
    rw [Real.exp_add, Real.exp_half,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ)<3),Real.exp_log (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 8*(3*T*P^2)*(2*P*Real.sqrt q) := by gcongr
    _ = 48*P^3*(T*Real.sqrt q) := by ring
    _ ≤ 48*(50*(1+logWidth k))^3*(T*Real.sqrt q) := by gcongr
    _ = (48*50^3)*(1+logWidth k)^3*Real.exp ((L:ℝ)*Real.log 3 + (b:ℝ)*Real.log 2/2) := by rw [←heq]; ring
    _ ≤ _ := hk


end
end AdaptiveDFT.RectangleAxisEnvelope

namespace AdaptiveDFT.AdaptiveWalshRecurrence
open Filter
theorem linearMiddle_logWidth_affine {k r child : ℕ} (hk : 0 < k)
    (hc : child ≤ 2 * linearMiddleDimension (linearQueryCount k) * linearMiddleColumns k r) :
    logWidth child ≤ (2/3 : ℝ) * logWidth k + 8 * Real.sqrt (logWidth k) + 41 := by
  let T := Nat.log 2 k
  let j := T/3
  let m := linearQueryCount k
  let L := linearLabelWidth m
  let b := linearAlphabetBits m
  let a := L+b+1
  let c := T+1-j
  let x := logWidth k
  have hdf : linearMiddleDimension m * linearMiddleColumns k r ≤ 2^(a+c) := by
    rw [pow_add]
    exact Nat.mul_le_mul (linear_dimension_le_pow m) (linear_columns_le_pow k r)
  have hdoub : child ≤ 2^(a+c+1) := by
    rw [pow_succ, Nat.mul_comm]
    exact hc.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hdf)
  have hpos : 0 < (2:ℕ)^(a+c+1) := by positivity
  have hchild : child+1 ≤ 2^(a+c+2) := by
    rw [show a+c+2 = (a+c+1)+1 by omega, pow_succ]
    omega
  have hn : 3*(a+c+2) ≤ 2*T+3*(L+b+5) := by
    dsimp only [a,c,j]
    omega
  have hnR : (3:ℝ)*((a+c+2:ℕ):ℝ) ≤ 2*(T:ℝ)+3*((L:ℝ)+(b:ℝ)+5) := by
    exact_mod_cast hn
  have he : ((a+c+2:ℕ):ℝ) ≤ (2/3:ℝ)*T+L+b+5 := by linarith
  have hlog := Real.log_le_log (show 0 < (child:ℝ)+1 by positivity)
    (show (child:ℝ)+1 ≤ (2:ℝ)^(a+c+2) by exact_mod_cast hchild)
  rw [Real.log_pow] at hlog
  have hT := Real.log_le_log (show 0 < (2:ℝ)^T by positivity)
    (show (2:ℝ)^T ≤ (k:ℝ)+1 by exact_mod_cast
      (Nat.pow_log_le_self 2 hk.ne').trans (Nat.le_succ k))
  rw [Real.log_pow] at hT
  change (T:ℝ)*Real.log 2 ≤ x at hT
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hL : (1/4:ℝ)*(L:ℝ) ≤ (L:ℝ)*Real.log 3 := by
    have h := mul_le_mul_of_nonneg_right (show (1/4:ℝ)≤Real.log 3 by
      linarith [Real.log_three_gt_d9]) (Nat.cast_nonneg (α:=ℝ) L)
    linarith
  have hb : (1/4:ℝ)*(b:ℝ) ≤ (b:ℝ)*Real.log 2/2 := by
    have h := mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) b)
    linarith
  have hbase : Real.sqrt (Real.log 3/3) ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by linarith [Real.log_three_lt_d9]⟩
  have hbal := linearQuery_label_balance k
  change (L:ℝ)*Real.log 3+(b:ℝ)*Real.log 2/2 ≤
    2*Real.sqrt (Real.log 3/3)*Real.sqrt x+9 at hbal
  have hmul := mul_le_mul_of_nonneg_right hbase (Real.sqrt_nonneg x)
  have hsmall : (L:ℝ)+b ≤ 8*Real.sqrt x+36 := by
    linarith only [hL,hb,hbal,hmul]
  have hE := mul_le_mul_of_nonneg_right he hlog2
  have hE' := mul_le_mul_of_nonneg_left hlog2hi
    (show 0 ≤ (L:ℝ)+b+5 by positivity)
  change logWidth child ≤ ((a+c+2:ℕ):ℝ)*Real.log 2 at hlog
  change logWidth child ≤ (2/3:ℝ)*x+8*Real.sqrt x+41
  nlinarith only [hlog,hE,hE',hsmall,hT]

theorem eventually_linearMiddle_logWidth_for {rho : ℝ} (hrho : (2/3:ℝ) < rho) :
    ∀ᶠ k : ℕ in atTop, ∀ r child : ℕ,
      child ≤ 2 * linearMiddleDimension (linearQueryCount k) * linearMiddleColumns k r →
      logWidth child ≤ rho * logWidth k := by
  let delta := rho - 2/3
  have hd : 0 < delta := sub_pos.mpr hrho
  have hlog : Tendsto logWidth atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    apply tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
    exact tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),
    hlog.eventually_ge_atTop (max 1 ((49/delta)^2))] with k hk hlarge
  intro r child hc
  let x := logWidth k
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hlarge
  have hx : 0 ≤ x := zero_le_one.trans hx1
  have hs1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1
  have hs : 49/delta ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hlarge)
  have hds : 49 ≤ delta*Real.sqrt x := by
    have h := (div_le_iff₀ hd).mp hs
    linarith
  have hm := mul_le_mul_of_nonneg_right hds (Real.sqrt_nonneg x)
  rw [mul_assoc, ←pow_two, Real.sq_sqrt hx] at hm
  exact (linearMiddle_logWidth_affine (show 0<k by omega) hc).trans (by
    change (2/3:ℝ)*x+8*Real.sqrt x+41 ≤ rho*x
    dsimp only [delta] at hm
    nlinarith only [hm,hs1])

end AdaptiveDFT.AdaptiveWalshRecurrence

namespace AdaptiveDFT.WidthRectangleAxisBudget
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Filter
open LinearMiddleWidthPlanRAM (m L b q W d f t B slots groups volume reserve)
open WidthRectangleCacheRAM (alpha colorBits)
open WidthRectangleLedger (callbacks freeIncidences)
open PreparedRectangleInvoice (price)
open RectangleAxisEnvelope (incidence coverFactor weight)
open AdaptiveRootFreeDriver (Ledger scale entryToll)
open AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
noncomputable section
theorem eventually_weight_for {a : ℝ} (ha : 2 * Real.sqrt (Real.log 3/3) < a) :
    ∀ᶠ k : ℕ in atTop, (∑ i ∈ range (callbacks k).length, weight k ((callbacks k).getD i 0)) ≤
      AdaptiveWalshRecurrence.squareRootEnvelope a k := by
  filter_upwards [RectangleAxisEnvelope.covering_axis_envelope_for ha,eventually_ge_atTop 10800] with k hk hs
  have hf : 0 < f k := (LinearMiddleWidthPlanRAM.active_iff k).mp (LinearMiddleWidthPlanRAM.active_large hs) |>.2
  have hd : 0 < d k := by rw [WidthRectangleCacheRAM.dim]; omega
  have hwidth (i : ℕ) (hi : i ∈ range (callbacks k).length) : (callbacks k).getD i 0≤2*d k*f k := by
    rw [Nat.mul_comm]
    apply WidthRectangleDescent.width_bound
    have hb := mem_range.mp hi
    rw [List.getD_eq_getElem _ _ hb]
    exact List.getElem_mem hb
  exact (LinearBundleLedger.bundled_axis_sum_le (fun i => (callbacks k).getD i 0) hf hd
    (RectangleAxisEnvelope.policy_pack k (reserve k)) hwidth (by positivity) (real_cells k hf)).trans (by
      simpa only [m,d] using hk)



/-- The actual guarded callback list satisfies any strict asymptotic margin. -/
theorem recursive_margins_for (ordinary : ℕ → ℕ) (K : ℕ)
    {a rho : ℝ} (ha : 2*Real.sqrt (Real.log 3/3) < a) (hrho : (2/3:ℝ)<rho) :
    ∀ᶠ k : ℕ in atTop,
      let L := (ledger ordinary).withCutoff K
      (∀ i < L.count k, logWidth (L.width k i) ≤ rho*logWidth k) ∧
      (∑ i ∈ range (L.count k), L.weight k i) ≤ squareRootEnvelope a k := by
  filter_upwards [eventually_weight_for ha,
    AdaptiveWalshRecurrence.eventually_linearMiddle_logWidth_for hrho,
    eventually_ge_atTop cutoff, eventually_ge_atTop K] with k hw hWidth hk hK
  intro L
  have hK' : ¬ k<K := by omega
  constructor
  · intro i hi
    have hix : i < (callbacks k).length := by
      simpa only [L,AdaptiveRootFreeDriver.Ledger.withCutoff,if_neg hK',
        ledger,PreparedRectangleInvoice.driverLedger,widths,if_pos hk] using hi
    have h := WidthRectangleDescent.width_bound k ((callbacks k)[i]) (List.getElem_mem hix)
    have h' : (callbacks k)[i] ≤ 2*d k*f k := by
      simpa [Nat.mul_comm] using h
    have hc := hWidth (reserve k) _ h'
    simpa only [L,AdaptiveRootFreeDriver.Ledger.withCutoff,if_neg hK',
        ledger,PreparedRectangleInvoice.driverLedger,widths,if_pos hk,
        List.getD_eq_getElem _ _ hix] using hc
  · simpa only [L,AdaptiveRootFreeDriver.Ledger.withCutoff,if_neg hK',
      Ledger.weight,scale,ledger,PreparedRectangleInvoice.driverLedger,widths,if_pos hk,
      Nat.cast_pow,Nat.cast_ofNat,weight] using hw

end
end AdaptiveDFT.WidthRectangleAxisBudget

namespace AdaptiveDFT.AdaptiveRootFreeDriver
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveWalshRecurrence (logWidth squareRootEnvelope closeRepairFree)
open Finset Filter Matrix
noncomputable section

theorem normalized_eq_opt (L : Ledger) (k : ℕ) :
    normalized L k = ((L.ordinary k+entryToll k : ℕ) : ℝ) / scale k +
      ∑ i ∈ range (L.count k), L.weight k i * normalized L (L.width k i) := by
  have hx (i : ℕ) : (fullWork L (L.width k i) : ℝ) / scale k =
      L.weight k i * normalized L (L.width k i) := by
    unfold Ledger.weight normalized
    field_simp [ne_of_gt (scale_pos _)]
  unfold normalized at ⊢
  rw [fullWork_eq, Ledger.charge]
  push_cast
  rw [add_right_comm, add_div, Finset.sum_div]
  apply congrArg (fun y => (((L.ordinary k : ℝ) + (entryToll k : ℝ)) / scale k) + y)
  apply sum_congr rfl
  intro i _
  change _ = L.weight k i * normalized L (L.width k i)
  exact hx i


def cellRateFor (C : ℝ) (k : ℕ) : ℕ :=
  ⌈Real.sqrt ((k:ℝ)+1) * squareRootEnvelope C k⌉₊

theorem normalized_bound_for (L : Ledger) {rho a C : ℝ}
    (hrho : 0≤rho) (hC : 0≤C) (hSetup : (5/8:ℝ)<C)
    (hMargin : a+C*Real.sqrt rho<C)
    (h : ∀ᶠ k : ℕ in atTop,
      ((L.ordinary k+entryToll k : ℕ) : ℝ) ≤ scale k * squareRootEnvelope (5/8) k ∧
      (∀ i < L.count k, logWidth (L.width k i) ≤ rho * logWidth k) ∧
      (∑ i ∈ range (L.count k), L.weight k i) ≤ squareRootEnvelope a k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, normalized L k ≤ M * squareRootEnvelope C k := by
  apply closeRepairFree (normalized L) L.count L.width L.weight rho (5/8) a C
    hrho hC hSetup hMargin
  filter_upwards [h] with k hk
  rcases hk with ⟨hOrd,hWidth,hSum⟩
  refine ⟨?_, ?_, hSum⟩
  · rw [normalized_eq_opt]
    have hx : ((L.ordinary k+entryToll k : ℕ) : ℝ) / scale k ≤ squareRootEnvelope (5/8) k :=
      (div_le_iff₀ (scale_pos k)).mpr (by rw [mul_comm]; exact hOrd)
    exact add_le_add_left hx _
  · intro i hi
    have hin := mem_range.mp hi
    exact ⟨div_nonneg (scale_pos _).le (scale_pos _).le, L.descends k i hin, hWidth i hin⟩

theorem charged_bound_for (L : Ledger) {C : ℝ}
    (h : ∃ M : ℝ, 1 ≤ M ∧ ∀ k, normalized L k ≤ M * squareRootEnvelope C k) :
    ∃ A : ℕ, ∀ k, fullWork L k+9 ≤ A*(2^k*cellRateFor C k+1) := by
  obtain ⟨M,hM,hBound⟩ := h
  let A : ℕ := ⌈M⌉₊
  have hA : M ≤ (A : ℝ) := Nat.le_ceil M
  refine ⟨A+9, fun k => ?_⟩
  have hX : (fullWork L k : ℝ) ≤ (M * squareRootEnvelope C k) * scale k :=
    (div_le_iff₀ (scale_pos k)).mp (hBound k)
  have hR : Real.sqrt ((k:ℝ)+1) * squareRootEnvelope C k ≤ (cellRateFor C k : ℝ) :=
    Nat.le_ceil _
  have hN : (fullWork L k : ℝ) ≤ (A : ℝ) * (((2^k : ℕ) : ℝ) * (cellRateFor C k : ℝ)) := by
    calc
      _ ≤ (M * squareRootEnvelope C k) * scale k := hX
      _ = M * (((2^k : ℕ) : ℝ) * (Real.sqrt ((k:ℝ)+1) * squareRootEnvelope C k)) := by
        unfold scale
        ring
      _ ≤ _ := by
        gcongr
        unfold squareRootEnvelope
        positivity
  have hNat : fullWork L k ≤ A * (2^k * cellRateFor C k) := by exact_mod_cast hN
  exact (Nat.add_le_add_right hNat 9).trans (by
    rw [Nat.add_mul, Nat.mul_add A]
    have h9 : 9 ≤ 9*(2^k*cellRateFor C k+1) := by omega
    omega)

end
end AdaptiveDFT.AdaptiveRootFreeDriver

namespace AdaptiveDFT.AdaptiveRootFreeKernelRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Filter
open AdaptiveRootFreeDriver (Ledger scale entryToll cellRateFor normalized output)
open AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
noncomputable section

/-- All coefficients strictly above the theoretical threshold, with the same
verified body and chargedLedger. The parameters below are proof parameters:
none is compiled into the RAM instruction tree. -/
theorem normalized_for (C : ℝ) (h5 : (5/8:ℝ)<C)
    (hgap : 2*Real.sqrt (Real.log 3/3) < C*(1-Real.sqrt (2/3:ℝ))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, normalized chargedLedger k ≤ M * squareRootEnvelope C k := by
  let a0 := 2*Real.sqrt (Real.log 3/3)
  let s0 := Real.sqrt (2/3:ℝ)
  let delta := C*(1-s0)-a0
  let a := a0+delta/3
  let s := s0+delta/(3*C)
  let rho := s^2
  have hC : 0<C := by linarith
  have hd : 0<delta := sub_pos.mpr hgap
  have ha : a0<a := by dsimp only [a]; linarith
  have hss : s0 < s := by dsimp only [s]; linarith [div_pos hd (show 0<3*C by positivity)]
  have hs0 : 0 ≤ s0 := Real.sqrt_nonneg _
  have hs : 0 ≤ s := hs0.trans hss.le
  have hrho : (2/3:ℝ)<rho := by
    have hsq : s0^2=(2/3:ℝ) := Real.sq_sqrt (by norm_num)
    change (2/3:ℝ) < s^2
    nlinarith only [hsq,mul_pos (sub_pos.mpr hss) (show 0 < s+s0 by linarith)]
  have hmul : C*(delta/(3*C))=delta/3 := by field_simp [ne_of_gt hC]
  have hmargin : a+C*Real.sqrt rho<C := by
    rw [show rho=s^2 by rfl,Real.sqrt_sq hs]
    dsimp only [a,s]
    have hdelta : delta=C-C*s0-a0 := by dsimp [delta]; ring
    nlinarith only [hd,hmul,hdelta]
  apply AdaptiveRootFreeDriver.normalized_bound_for chargedLedger
    (rho:=rho) (a:=a) ((by norm_num : (0:ℝ)≤2/3).trans hrho.le) hC.le h5 hmargin
  filter_upwards [WidthRectangleSetup.ordinary,
    WidthRectangleAxisBudget.recursive_margins_for ordinary cutoff ha hrho,
    eventually_ge_atTop cutoff] with k hOrd hRec hk
  refine ⟨?_,hRec⟩
  simpa only [chargedLedger,ledger,AdaptiveRootFreeDriver.Ledger.withCutoff,
    if_neg (show ¬k<cutoff by omega),WidthRectangleAxisBudget.ledger,
    PreparedRectangleInvoice.driverLedger, ordinary] using hOrd

theorem can_for (C : ℝ) (h5 : (5/8:ℝ)<C)
    (hgap : 2*Real.sqrt (Real.log 3/3) < C*(1-Real.sqrt (2/3:ℝ)))
    (cl : Paint) (mode : Bool) {I : Type} (k : I → ℕ) (v : ∀ i, Binary.Bits (k i) → ℂ) :
    Can mode (fun i => 2^k i) (p w (a (c cl))) (a (c cl))
      (fun i => (k i,(Binary.bits (k i)).tape (v i)))
      (fun i => output (k i) (v i)) (fun i => 2^k i*cellRateFor C (k i)) := by
  obtain ⟨A,hA⟩ := AdaptiveRootFreeDriver.charged_bound_for chargedLedger (normalized_for C h5 hgap)
  have hDegree : 1≤degree :=
    ((by decide : 1 ≤ 4).trans (WidthRuntimeLimits.degree_ge.trans (le_max_left _ _)))
  apply RootFreePaintRAM.signal_can (k := k) cl mode
  refine ⟨AdaptiveRootFreeDriver.close body,A,degree,fun i => ?_⟩
  simpa [AdaptiveRootFreeDriver.input,AdaptiveRootFreeDriver.peak,Bank.cap,Bank.closed] using
    ((AdaptiveRootFreeDriver.close_ok body chargedLedger degree hDegree local_step (k i) (v i)).mono
      (hA (k i)) le_rfl)


/-- Limiting coefficient of the repair-free Walsh recurrence. -/
def limitingCoefficient : ℝ :=
  2 * Real.sqrt (Real.log 3) * (Real.sqrt 3 + Real.sqrt 2)

theorem limitingCoefficient_mul :
    limitingCoefficient * (1 - Real.sqrt (2/3 : ℝ)) =
      2 * Real.sqrt (Real.log 3 / 3) := by
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hthree : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hprod : (Real.sqrt 3 + Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2) = 1 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [limitingCoefficient, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hlog]
  calc
    _ = 2 * (Real.sqrt (Real.log 3) / Real.sqrt 3) *
        ((Real.sqrt 3 + Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2)) := by
      field_simp [hthree]
    _ = _ := by rw [hprod, mul_one]

theorem setup_lt_limitingCoefficient : (5/8 : ℝ) < limitingCoefficient := by
  have hlog : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have h₁ : 1 ≤ Real.sqrt (Real.log 3) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlog
  have h₂ : 1 ≤ Real.sqrt 3 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 3)
  have h : (2 : ℝ) * 1 * (1 + 0) ≤ limitingCoefficient := by
    unfold limitingCoefficient
    gcongr
    exact Real.sqrt_nonneg _
  linarith

theorem gap_of_lt {C : ℝ} (h : limitingCoefficient < C) :
    2 * Real.sqrt (Real.log 3 / 3) < C * (1 - Real.sqrt (2/3 : ℝ)) := by
  rw [← limitingCoefficient_mul]
  have hs : Real.sqrt (2/3 : ℝ) < 1 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact mul_lt_mul_of_pos_right h (sub_pos.mpr hs)

end
end AdaptiveDFT.AdaptiveRootFreeKernelRAM


