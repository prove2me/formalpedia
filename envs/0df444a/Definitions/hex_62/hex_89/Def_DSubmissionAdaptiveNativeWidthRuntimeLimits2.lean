-- Prove2me | Definitions.hex_62.hex_89.Def_DSubmissionAdaptiveNativeWidthRuntimeLimits2
-- name    : DSubmissionAdaptiveNativeWidthRuntimeLimits2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:40:12.681774+00:00
-- url     : https://prove2.me/theorems/62892586-057c-5916-9826-d8f953f0db0f
-- title:
--   D module Submission.AdaptiveNative.WidthRuntimeLimits
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_8a.hex_af.Def_DSubmissionAdaptiveNativeWidthBoundaryExecution2
import Definitions.hex_e4.hex_e6.Def_DSubmissionAdaptiveNativeWidthRectangleSetupCap2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # One polynomial runtime ceiling for the emitted Walsh step -/

namespace AdaptiveDFT.WidthRuntimeLimits
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Filter
open LinearMiddleWidthPlanRAM (m L f t W B slots groups volume arity low tail labelBits)
open WidthRectangleCacheRAM (alpha colorBits)
open WidthRectanglePlansRAM (size)
open LinearMiddleTraversalSetupRAM (bits exponent)
open AdaptiveRootFreeDriver (peak)
open WidthRectangleOrdinary (fragments)
noncomputable section

def degree : ℕ := max 4 (max LinearMiddleWidthPlanRAM.wordDegree 3)
theorem degree_ge : 4 ≤ degree := le_max_left _ _

structure Limits (k cap : ℕ) : Prop where
  boundary : ∀ src dst, WidthBoundaryExecution.capacity k src dst≤cap
  bank : W k+B k+volume k+2≤cap
  grade : t k+2≤cap
  exponent : t k+LinearMiddleTraversalSetupRAM.exponent k+3≤cap
  crossing : ∀ r < t k, t k+r+W k+size k (r+1)+volume k+2≤cap
  scheduler : FlatMiddleSchedulerRAM.peak (W k) (B k) (volume k) (slots k) (2^k)≤cap
  final : 2^k+2^low k*2^tail k+tail k+4≤cap

theorem eventually_limits : ∀ᶠ k : ℕ in atTop, Limits k (peak degree k) := by
  filter_upwards [eventually_ge_atTop 10800,WidthSetupAbsorption.polynomial_volume (20*40)] with k hk hAbsorb
  let N := (2:ℕ)^k
  have hN : 8≤N := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ k)
  have hkN : k≤N := Nat.lt_two_pow_self.le
  have hf : 0 < f k := ((LinearMiddleWidthPlanRAM.active_iff k).mp (LinearMiddleWidthPlanRAM.active_large hk)).2
  have hA : arity k≤k := (Nat.le_mul_of_pos_left _ hf).trans (LinearMiddleWidthPlanRAM.low_le k)
  have ht : t k≤k := by
    have ht' := LinearMiddleTraversalSetupRAM.grade_bits_fit (k:=k) (by omega)
    unfold bits at ht'
    omega
  have hBits : bits k≤k := by
    have ht' := LinearMiddleTraversalSetupRAM.grade_bits_fit (k:=k) (by omega)
    omega
  have hSize (r : ℕ) : size k r≤N :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hBits)
  have hB : B k≤N := by
    rw [LinearMiddleWidthPlanRAM.middle_size]
    exact hSize (t k)
  have hVol : volume k≤N := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (LinearMiddleWidthPlanRAM.low_le k)
  have hW : W k≤N := by
    have h := (LinearMiddleWidthPlanRAM.scheduled_split k hf).1
    change N=groups k*(W k*slots k*volume k) at h
    have hg : 0 < groups k := Nat.two_pow_pos _
    have hslots : 0 < slots k := Nat.two_pow_pos _
    have hv : 0 < volume k := Nat.two_pow_pos _
    rw [h]
    exact ((Nat.le_mul_of_pos_right _ hslots).trans (Nat.le_mul_of_pos_right _ hv)).trans
      (Nat.le_mul_of_pos_left _ hg)
  have hProduct : L k*colorBits k≤N := by
    have h0 : L k*colorBits k≤labelBits k := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    exact h0.trans ((Nat.lt_two_pow_self (n:=labelBits k)).le.trans hW)
  have hHalf : 2*(m k+L k*alpha k+1)=arity k := by
    unfold arity
    rw [WidthRectangleCacheRAM.dim]
    omega
  have hM : m k≤N := by omega
  have hE : exponent k≤N := (Nat.div_le_self _ _).trans ((LinearMiddleWidthPlanRAM.low_le k).trans hkN)
  have hDominant : 3*N*N+20*N+30≤peak degree k := by
    have ht : 16≤(N+2)^2 := by nlinarith
    have hm := Nat.mul_le_mul_right ((N+2)^2) ht
    have h4 : (N+2)^2*(N+2)^2=(N+2)^4 := by ring
    rw [h4] at hm
    have h : (N+2)^4 ≤ peak degree k := Nat.pow_le_pow_right (by omega : 0 < N+2) degree_ge
    have hb : 3*N*N+20*N+30≤16*(N+2)^2 := by nlinarith
    exact hb.trans (hm.trans h)
  constructor
  · intro src dst
    have hc : (PreparedBoundaryAssemblyRAM.records (fragments k src dst)).len+(fragments k src dst).len≤N := by
      have h1 := WidthRectangleSetup.plan_size k src dst hf
      change (PreparedBoundaryAssemblyRAM.records (fragments k src dst)).len+(fragments k src dst).len≤
        WidthSetupCacheBounds.base k^40 at h1
      have h2 := Nat.pow_le_pow_left (WidthSetupCacheBounds.base_bound k (by omega)) 40
      rw [←pow_mul] at h2
      exact h1.trans (h2.trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hAbsorb))
    have hS := hSize src
    have hD := hSize dst
    have hWV : W k*volume k≤N*N := Nat.mul_le_mul hW hVol
    apply le_trans _ hDominant
    dsimp only [WidthBoundaryExecution.capacity,FreeGradeKernelRAM.capRequired]
    rw [WidthBoundarySemantics.volume_eq k,←WidthRectangleCacheRAM.labels k,hHalf]
    have hThree : 3*N*N=3*(N*N) := by ring
    rw [hThree]
    have hLabels := WidthRectangleCacheRAM.labels k
    rw [hLabels]
    omega
  · exact (show W k+B k+volume k+2≤3*N*N+20*N+30 by omega).trans hDominant
  · exact (show t k+2≤3*N*N+20*N+30 by omega).trans hDominant
  · exact (show t k+exponent k+3≤3*N*N+20*N+30 by omega).trans hDominant
  · intro r hr
    have hh := hSize (r+1)
    exact (show t k+r+W k+size k (r+1)+volume k+2≤3*N*N+20*N+30 by omega).trans hDominant
  · exact ((LinearMiddleWidthPlanRAM.scheduler_bounds k hf).2.trans
      (show 10*N+20≤3*N*N+20*N+30 by omega)).trans hDominant
  · rw [←pow_add,LinearMiddleWidthPlanRAM.split]
    have hT : tail k≤N := (Nat.sub_le ..).trans hkN
    exact (show N+N+tail k+4≤3*N*N+20*N+30 by omega).trans hDominant

end
end AdaptiveDFT.WidthRuntimeLimits


