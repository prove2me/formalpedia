-- Prove2me | Definitions.hex_6c.hex_5d.Def_DSubmissionAdaptiveNativeWidthRectangleDescent2
-- name    : DSubmissionAdaptiveNativeWidthRectangleDescent2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:25:32.032742+00:00
-- url     : https://prove2.me/theorems/6c5d9cb0-bd1b-5908-8a06-fc3842f4f130
-- title:
--   D module Submission.AdaptiveNative.WidthRectangleDescent
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_19.hex_89.Def_DSubmissionAdaptiveNativeWidthRectangleLedger2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Bound every callback in the emitted width-specific schedule -/

namespace AdaptiveDFT.WidthRectangleDescent
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Filter
open LinearMiddleWidthPlanRAM (m f L d volume reserve)
open WidthRectangleCacheRAM (alpha)
open WidthRectangleLedger (charged free callbacks)
open PreparedRectangleInvoice (price pieceWidths)
noncomputable section

def maxWidth (k : ℕ) := f k*(2*d k)

def excess (k u : ℕ) := if maxWidth k<u then 1 else 0

theorem charged_zero (k src dst : ℕ) : charged k src dst (excess k)=0 := by
  unfold charged
  simp only
  apply sum_eq_zero
  intro s _
  apply sum_eq_zero
  intro i _
  let M := LinearChargedDescriptorsRAM.members (alpha k+2) (L k) s i
  let R := LinearMiddleTraversalSetupRAM.rankTable (LinearMiddleTraversalSetupRAM.bits k) src dst
  let ha := WidthRectangleCacheRAM.alpha_even k
  let G := ChargedPreparedPlanRAM.geometry (L k) (alpha k) (m k) (f k) ha M
  let norm := (((2:ℂ)^((L k*alpha k+2)*f k))⁻¹)*LinearChargedCoefficientsRAM.coeff (L k) s
  let P := ChargedPreparedPlanRAM.plan G (WidthRectanglePlansRAM.size k dst) (volume k) norm R
  change price (excess k) (PreparedRectangleInvoice.Charged.widths (f k) P)=0
  rw [PreparedRectangleInvoice.Charged.prices]
  apply sum_eq_zero
  intro j hj
  have hj' : j < m k := mem_range.mp hj
  rw [show ChargedRectangleQueriesRAM.atQuery P.2 j=ChargedPreparedPlanRAM.queryAt G R j from
    ChargedPreparedPlanRAM.query_read G R _ _ norm hj']
  have hw : RectangleCallbackLedgerRAM.Charged.width (f k) (ChargedPreparedPlanRAM.queryAt G R j)=maxWidth k := by
    unfold RectangleCallbackLedgerRAM.Charged.width
    rw [ChargedPlanSemantics.selectedCount (L:=L k) (f:=f k) ha M R ⟨j,hj'⟩,
      maxWidth,WidthRectangleCacheRAM.dim]
  simp [PreparedRectangleInvoice.Charged.queryWidths,price,hw,excess]

theorem free_one_zero (k count rin rout : ℕ) (Y : FreeRectangleCacheRAM.Result.T)
    (R : FreePreparedPlanRAM.Ranks.T)
    (hY : FreeRectangleCacheRAM.BundleShape (m k) (d k-1) (f k) (volume k) count Y) :
    price (excess k) (pieceWidths (f k) (run FreeRectangleCacheRAM.fragment (Y,(rin,rout),R)).val.1)=0 := by
  obtain ⟨I,⟨⟨⟨⟨⟨H,m'⟩,hs,hd⟩,⟨f',ell⟩,V'⟩,scale⟩,⟨S,D⟩,spec,A,B⟩⟩ := Y
  change H=m k+(d k-1) ∧ m'=m k ∧ f'=f k ∧ V'=volume k ∧
    0 < hs ∧ hs≤d k-1 ∧ 0 < hd ∧ hd≤d k-1 ∧ S.len=count ∧ D.len=count at hY
  obtain ⟨hH,hm,hf',hV',_,hsa,_,hda,_,_⟩ := hY
  subst H m' f' V'
  change price (excess k) (pieceWidths (f k) (run FreeRectangleCacheRAM.fragment
    ((I,FreePreparedPlanRAM.cache (m k+(d k-1)) (m k) hs hd (f k) ell (volume k) scale S D spec A B),
      (rin,rout),R)).val.1)=_
  rw [(FreeRectangleCacheRAM.fragment_ok (m k+(d k-1)) (m k) hs hd (f k) ell (volume k)
    rin rout scale S D spec A B I R).result]
  have hbound (h : ℕ) (hh : h≤d k-1) : excess k (f k*(2*h))=0 := by
    unfold excess maxWidth
    rw [if_neg (not_lt_of_ge (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hh.trans (Nat.sub_le ..)))))]
  simp [pieceWidths,PreparedRectangleInvoice.Free.widths,PreparedRectangleInvoice.Free.endpointWidths,
    FreeRectangleBoundaryRAM.plan,FreeRectangleEndpointsRAM.config,price,hbound _ hsa,hbound _ hda]

theorem free_zero (k src dst : ℕ) : free k src dst (excess k)=0 := by
  unfold free
  simp only
  apply sum_eq_zero
  intro s hs
  apply sum_eq_zero
  intro i hi
  exact free_one_zero k _ _ _ _ _
    (WidthRectangleCacheRAM.free_geometry k (mem_range.mp hs) (mem_range.mp hi)).2

theorem width_bound (k u : ℕ) (hu : u ∈ callbacks k) : u≤f k*(2*d k) := by
  have hz : price (excess k) (callbacks k)=0 := by
    rw [WidthRectangleLedger.callback_price]
    simp [charged_zero,free_zero]
  have hmap : excess k u ∈ (callbacks k).map (excess k) := List.mem_map.mpr ⟨u,hu,rfl⟩
  have hb := List.le_sum_of_mem hmap
  change excess k u≤price (excess k) (callbacks k) at hb
  rw [hz] at hb
  by_contra h
  have hl : maxWidth k<u := lt_of_not_ge h
  rw [excess,if_pos hl] at hb
  omega

/-- Strict descent and the pinned logarithmic contraction for each actual
callback of the existing planner after the fixed small-width cutoff. -/
theorem eventually_contract : ∀ᶠ k : ℕ in atTop, ∀ u ∈ callbacks k,
    u < k ∧ AdaptiveWalshRecurrence.logWidth u ≤ (67/100:ℝ)*AdaptiveWalshRecurrence.logWidth k := by
  filter_upwards [AdaptiveWalshRecurrence.eventually_linearMiddle_logWidth,eventually_ge_atTop (1:ℕ)] with k h hpos
  intro u hu
  have hb := width_bound k u hu
  have hb' : u≤2*AdaptiveWalshRecurrence.linearMiddleDimension (AdaptiveWalshRecurrence.linearQueryCount k)*
      AdaptiveWalshRecurrence.linearMiddleColumns k (reserve k) := by
    rw [Nat.mul_comm]
    exact hb
  have hc := h (reserve k) u hb'
  refine ⟨?_,hc⟩
  by_contra hn
  have hw : AdaptiveWalshRecurrence.logWidth k ≤ AdaptiveWalshRecurrence.logWidth u :=
    Real.log_le_log (by exact_mod_cast Nat.succ_pos k) (by exact_mod_cast Nat.add_le_add_right (le_of_not_gt hn) 1)
  have hp : 0 < AdaptiveWalshRecurrence.logWidth k :=
    Real.log_pos (by exact_mod_cast Nat.succ_lt_succ (show 0 < k by omega))
  linarith

end
end AdaptiveDFT.WidthRectangleDescent


