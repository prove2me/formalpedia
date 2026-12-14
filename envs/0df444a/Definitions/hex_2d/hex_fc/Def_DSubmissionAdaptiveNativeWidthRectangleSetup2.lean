-- Prove2me | Definitions.hex_2d.hex_fc.Def_DSubmissionAdaptiveNativeWidthRectangleSetup2
-- name    : DSubmissionAdaptiveNativeWidthRectangleSetup2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:37:02.99797+00:00
-- url     : https://prove2.me/theorems/2dfc13a8-b26b-59a9-8e85-dec78733174f
-- title:
--   D module Submission.AdaptiveNative.WidthRectangleSetup
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_bd.hex_3a.Def_DSubmissionAdaptiveNativeWidthSetupCacheBounds2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # One-time work of the actual width-only prepared scheduler -/
namespace AdaptiveDFT.WidthRectangleSetup
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Filter
open WidthSetupArithmetic
open LinearMiddleWidthPlanRAM (m b L f W t d volume)
open WidthRectangleCacheRAM (alpha colorBits)
open WidthSetupCacheBounds (base)
noncomputable section
set_option maxHeartbeats 1600000

theorem plan_size (k src dst : ℕ) (hf : 0 < f k) :
    let P := WidthRectangleOrdinary.fragments k src dst
    Small (base k) ((PreparedBoundaryAssemblyRAM.records P).len+P.len) 40 := by
  intro P
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,_,hmask,_,_,_,_,_,_,_,_,_⟩ := WidthSetupCacheBounds.sizes k 0 (Nat.zero_le _)
  have hB : b k ≤ base k := by
    have h := Nat.lt_two_pow_self (n:=colorBits k+1)
    have hq := (WidthSetupCacheBounds.sizes k 0 (Nat.zero_le _)).alphabet
    have he : b k ≤ colorBits k+1 := by unfold colorBits; omega
    omega
  have h3 : Small (base k) (3^(L k)) 2 := by
    change 3^L k ≤ base k^2
    calc
      _ ≤ 4^L k := Nat.pow_le_pow_left (by decide) _
      _ = (2^L k)^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_left hmask _
  apply (WidthRectangleOrdinary.fragment_size k src dst hf).trans
  change Small _ (17000*W k*(2^L k+3^L k*(1+L k*b k)^2)) 40
  rw [show 17000=2*8500 by decide]
  exact WidthSetupArithmetic.small_le (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_mul (small_var h2) (WidthSetupArithmetic.small_var (by omega))) (small_var hW)) (WidthSetupArithmetic.small_add h2 (small_var hmask) (WidthSetupArithmetic.small_mul h3 (small_pow 2 (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_var (by omega)) (WidthSetupArithmetic.small_mul (small_var hL) (small_var hB))))))) h2 (by omega)

theorem local_work (k src dst : ℕ) (hf : 0 < f k) :
    Small (base k) (WidthRectanglePlansRAM.localWork k src dst) 400 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,_,hmask,_,_,_,_,_,_,_,_,_⟩ := WidthSetupCacheBounds.sizes k 0 (Nat.zero_le _)
  let P := WidthRectangleOrdinary.fragments k src dst
  let F := WidthRectangleCacheRAM.free k
  have h := plan_size k src dst hf
  change Small (base k) ((PreparedBoundaryAssemblyRAM.records P).len+P.len) 40 at h
  have hR : Small (base k) (PreparedBoundaryAssemblyRAM.records P).len 40 := (Nat.le_add_right ..).trans h
  have hP : Small (base k) P.len 40 := (Nat.le_add_left ..).trans h
  have hlen : P.len=ChargedPlanFragmentsRAM.count (L k) (alpha k)+FreePlanFragmentsRAM.count F := by
    change (ChargedPlanFragmentsRAM.output _ _ _ _ _ _ _ _).len+(FreePlanFragmentsRAM.output F _ _ _).len=_
    rw [ChargedPlanFragmentsRAM.output_len,FreePlanFragmentsRAM.output_len]
  have hC : Small (base k) (ChargedPlanFragmentsRAM.count (L k) (alpha k)) 40 :=
    (Nat.le_add_right ..).trans (hlen ▸ hP)
  have hF : Small (base k) (FreePlanFragmentsRAM.count F) 40 :=
    (Nat.le_add_left ..).trans (hlen ▸ hP)
  have hFL : Small (base k) F.len 3 := by
    change Small _ ((L k+1)/2) 3
    exact WidthSetupArithmetic.small_le (WidthSetupArithmetic.small_div (WidthSetupArithmetic.small_add h2 (small_var hL) (WidthSetupArithmetic.small_var (by omega)))) h2 (by omega)
  change Small _ (ChargedPlanFragmentsRAM.work (L k) (alpha k) (m k)+FreePlanFragmentsRAM.work F (m k)+
    GradeBoundaryPlanRAM.assemblyWork (W k) P+100) 400
  simp only [ChargedPlanFragmentsRAM.work,ChargedPreparedPlanRAM.emitWork,ChargedPreparedPlanRAM.half,
    FreePlanFragmentsRAM.work,GradeBoundaryPlanRAM.assemblyWork]
  exact WidthSetupArithmetic.small_le (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_add h2 (small_var hL) (small_var h2)) (WidthSetupArithmetic.small_add h2 hC (WidthSetupArithmetic.small_var (by omega)))) (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_add h2 (small_var hm) (WidthSetupArithmetic.small_var (by omega))) (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_var (by omega)) (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_mul (small_var h2) (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_add h2 (small_var hm) (WidthSetupArithmetic.small_mul (small_var hL) (small_var ha))) (WidthSetupArithmetic.small_var (by omega)))) (WidthSetupArithmetic.small_var (by omega)))) (WidthSetupArithmetic.small_var (by omega)))) (WidthSetupArithmetic.small_var (by omega))) (WidthSetupArithmetic.small_var (by omega)))) (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_add h2 hFL (WidthSetupArithmetic.small_var (by omega))) (WidthSetupArithmetic.small_add h2 hF (WidthSetupArithmetic.small_var (by omega)))) (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_var (by omega)) (WidthSetupArithmetic.small_add h2 (small_var hm) (WidthSetupArithmetic.small_var (by omega)))) (WidthSetupArithmetic.small_var (by omega))))) (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_var (by omega)) (WidthSetupArithmetic.small_add h2 hR (WidthSetupArithmetic.small_var (by omega)))) (WidthSetupArithmetic.small_add h2 hP (WidthSetupArithmetic.small_var (by omega)))) (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_var (by omega)) (WidthSetupArithmetic.small_add h2 (small_var hW) (WidthSetupArithmetic.small_var (by omega)))) (small_pow 2 (WidthSetupArithmetic.small_add h2 hR (WidthSetupArithmetic.small_var (by omega)))))) (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_var (by omega)) (WidthSetupArithmetic.small_add h2 hP (WidthSetupArithmetic.small_var (by omega))))) (WidthSetupArithmetic.small_var (by omega)))) (WidthSetupArithmetic.small_var (by omega))) h2 (by omega)

theorem plan_work (k : ℕ) (hf : 0 < f k) :
    Linear (base k) (volume k) (WidthRectanglePlansRAM.work k) 2600 := by
  have H := WidthSetupCacheBounds.sizes k 0 (Nat.zero_le _)
  have h2 := H.two
  have hN := H.big
  have hV := H.vol
  have hm := H.queries
  have hT : t k ≤ base k := by
    have hh := LinearMiddleWidthPlanRAM.twice_t k
    omega
  have ht : Small (base k) (t k+1) 3 := by exact WidthSetupArithmetic.small_le (WidthSetupArithmetic.small_add h2 (small_var hT) (WidthSetupArithmetic.small_var (by omega))) h2 (by omega)
  have hB : Small (base k) (WidthRectanglePlansRAM.boundaries k (WidthRectanglePlansRAM.localWork k)) (3+(3+400)) := by
    apply small_sum ht
    intro i _
    apply small_sum ht
    intro j _
    split
    · exact local_work k i j hf
    · exact Nat.zero_le _
  have hc := WidthSetupCacheBounds.cache_work k hf
  let blank := PlannerBlankRAM.work PreparedGradeBoundaryRAM.Plan
  have hBlank : blank ≤ base k := (by decide : PlannerBlankRAM.work PreparedGradeBoundaryRAM.Plan ≤ 10000).trans hN
  change Linear _ _ (WidthRectangleCacheRAM.work k+100+
    (((WidthRectanglePlansRAM.boundaries k (WidthRectanglePlansRAM.localWork k)+500+blank)+4)*(t k+1)+50)*(t k+1)) 2600
  exact WidthSetupArithmetic.linear_le (linear_add h2 (linear_add h2 hc (linearSmall hV (WidthSetupArithmetic.small_var (by omega)))) (linearSmall hV (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_mul (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_add h2 (WidthSetupArithmetic.small_add h2 hB (WidthSetupArithmetic.small_var (by omega))) (small_var hBlank)) (WidthSetupArithmetic.small_var (by omega))) ht) (WidthSetupArithmetic.small_var (by omega))) ht))) h2 (by omega)

def prepareWork (k : ℕ) := LinearMiddleTraversalSetupRAM.work k+WidthRectanglePlansRAM.work k+14

set_option exponentiation.threshold 2600 in
/-- Eventual integer invoice for the exact expression in the checked preparation theorem. -/
theorem prepare_linear :
    ∀ᶠ k : ℕ in atTop, prepareWork k ≤ 20000*2^k := by
  filter_upwards [eventually_ge_atTop 10800,WidthSetupAbsorption.polynomial_volume (20*2600),
    WidthSetupAbsorption.polynomial_volume LinearMiddleWidthPlanRAM.workDegree] with k hk hvol hwidth
  have hf := ((LinearMiddleWidthPlanRAM.active_iff k).mp (LinearMiddleWidthPlanRAM.active_large hk)).2
  have hB := WidthSetupCacheBounds.base_bound k (by omega)
  have hV : 0 < volume k := Nat.two_pow_pos _
  have hplan := (plan_work k hf).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB 2600))
  rw [←pow_mul] at hplan
  have hP := hplan.trans hvol
  have hW := (Nat.le_mul_of_pos_right ((k+2)^LinearMiddleWidthPlanRAM.workDegree) hV).trans hwidth
  have hS := LinearMiddleTraversalSetupRAM.setup_linear (k:=k) (by omega)
  have hpos := Nat.two_pow_pos k
  unfold prepareWork LinearMiddleTraversalSetupRAM.work
  omega

theorem prepare_envelope :
    ∀ᶠ k : ℕ in atTop, (prepareWork k:ℝ) ≤ 20000*AdaptivePreparedOrdinaryBudget.factor k*AdaptiveRootFreeDriver.scale k := by
  filter_upwards [prepare_linear] with k h
  have hN : (prepareWork k:ℝ) ≤ 20000*(2:ℝ)^k := by exact_mod_cast h
  have hs : 1 ≤ Real.sqrt ((k:ℝ)+1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg k) : (1:ℝ) ≤ (k:ℝ)+1)
  have hF := AdaptivePreparedOrdinaryBudget.factor_one k
  apply hN.trans
  unfold AdaptiveRootFreeDriver.scale
  push_cast
  calc
    _ = 20000*1*((2:ℝ)^k*1) := by ring
    _ ≤ _ := by gcongr

theorem ordinary :
    ∀ᶠ k : ℕ in atTop,
      ((AdaptivePreparedStepRAM.ordinary (prepareWork k) k (LinearMiddleWidthPlanRAM.tail k) (LinearMiddleWidthPlanRAM.B k)
        (LinearMiddleWidthPlanRAM.slots k) (LinearMiddleWidthPlanRAM.groups k) (fun _ _ => WidthRectangleOrdinary.bankWork k)+6+
        AdaptiveRootFreeDriver.entryToll k : ℕ) : ℝ) ≤
      AdaptiveRootFreeDriver.scale k*AdaptiveWalshRecurrence.squareRootEnvelope (5/8) k :=
  WidthRectangleOrdinary.eventually_ordinary prepareWork 20000 (by norm_num) prepare_envelope

end
end AdaptiveDFT.WidthRectangleSetup


