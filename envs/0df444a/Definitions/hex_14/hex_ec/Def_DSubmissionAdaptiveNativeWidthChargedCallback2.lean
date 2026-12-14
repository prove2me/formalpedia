-- Prove2me | Definitions.hex_14.hex_ec.Def_DSubmissionAdaptiveNativeWidthChargedCallback2
-- name    : DSubmissionAdaptiveNativeWidthChargedCallback2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:27:08.5835+00:00
-- url     : https://prove2.me/theorems/14ecc5cf-bb8a-5cf5-8daf-b8c8f92c0988
-- title:
--   D module Submission.AdaptiveNative.WidthChargedCallback
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_61.hex_fc.Def_DSubmissionAdaptiveNativeWidthRectangleAxisBudget3
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The common charged width occurs in the actual callback ledger -/
namespace AdaptiveDFT.WidthChargedCallback
open OAI.PowerSaving OAI.PowerSaving.RAM Finset
open LinearMiddleWidthPlanRAM (m f L d t B groups slots volume)
open WidthRectangleLedger (callbacks charged free)
open WidthRectangleCacheRAM (alpha)
open PreparedRectangleInvoice (price)
noncomputable section

theorem charged_tariff (k src dst : ℕ) (p q : ℕ → ℕ) (he : p (f k*(2*d k))=q (f k*(2*d k))) :
    charged k src dst p=charged k src dst q := by
  unfold charged
  simp only
  apply sum_congr rfl; intro s _
  apply sum_congr rfl; intro i _
  let M := LinearChargedDescriptorsRAM.members (alpha k+2) (L k) s i
  let R := LinearMiddleTraversalSetupRAM.rankTable (LinearMiddleTraversalSetupRAM.bits k) src dst
  let ha := WidthRectangleCacheRAM.alpha_even k
  let G := ChargedPreparedPlanRAM.geometry (L k) (alpha k) (m k) (f k) ha M
  let norm := (((2:ℂ)^((L k*alpha k+2)*f k))⁻¹)*LinearChargedCoefficientsRAM.coeff (L k) s
  let P := ChargedPreparedPlanRAM.plan G (WidthRectanglePlansRAM.size k dst) (volume k) norm R
  change price p (PreparedRectangleInvoice.Charged.widths (f k) P)=price q (PreparedRectangleInvoice.Charged.widths (f k) P)
  rw [PreparedRectangleInvoice.Charged.prices,PreparedRectangleInvoice.Charged.prices]
  apply sum_congr rfl; intro j hj
  have hj' : j < m k := mem_range.mp hj
  rw [show ChargedRectangleQueriesRAM.atQuery P.2 j=ChargedPreparedPlanRAM.queryAt G R j from ChargedPreparedPlanRAM.query_read G R _ _ norm hj']
  have hw : RectangleCallbackLedgerRAM.Charged.width (f k) (ChargedPreparedPlanRAM.queryAt G R j)=f k*(2*d k) := by
    unfold RectangleCallbackLedgerRAM.Charged.width
    rw [ChargedPlanSemantics.selectedCount (L:=L k) (f:=f k) ha M R ⟨j,hj'⟩,WidthRectangleCacheRAM.dim]
  simp [PreparedRectangleInvoice.Charged.queryWidths,price,hw,he]

/-- At every width with a positive packed column count, the actual emitted
visits include a charged callback. The first upward grade edge already
supplies a positive-volume witness. -/
theorem mem (k : ℕ) (hf : 0<f k) : f k*(2*d k)∈callbacks k := by
  classical
  let u := f k*(2*d k)
  let p := fun n => if n=u then 2^n else 0
  have he : p u=2^u := if_pos rfl
  have hcount : 0<ChargedPlanFragmentsRAM.count (L k) (alpha k) := by
    have h := single_le_sum (f:=LinearChargedDescriptorsRAM.total (alpha k+2) (L k))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.zero_lt_succ ((L k)/2)))
    apply Nat.lt_of_lt_of_le (by decide : 0<1)
    simpa [ChargedPlanFragmentsRAM.count,LinearChargedDescriptorsRAM.total] using h
  have first : 0<charged k 0 1 p := by
    rw [charged_tariff k 0 1 p (fun n => 2^n) he]
    have e := WidthRectangleLedger.charged_edge_volume k 0 true hf
    change charged k 0 1 (fun n => 2^n)=_ at e
    rw [e,Nat.choose_zero_right,mul_one]
    exact Nat.mul_pos (Nat.mul_pos hcount (WidthRectangleCacheRAM.queries_pos k)) (Nat.two_pow_pos _)
  let costs := fun i => charged k (t k-i) (t k-i-1) p+free k (t k-i) (t k-i-1) p+
    (charged k i (i+1) p+free k i (i+1) p)
  have h0 : charged k 0 1 p≤costs 0 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have ht : 0<t k := by have := LinearMiddleWidthPlanRAM.twice_t k; omega
  have hsum := single_le_sum (f:=costs) (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)
  have nonzero : 0<price p (callbacks k) := by
    rw [WidthRectangleLedger.callback_price]
    exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.zero_lt_succ _)) (first.trans_le (h0.trans hsum))
  by_contra hn
  have hz (l : List ℕ) (hl : u∉l) : price p l=0 := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : x≠u := fun h => hl (h ▸ List.mem_cons_self)
      have ht : u∉xs := fun h => hl (List.mem_cons_of_mem _ h)
      change p x+price p xs=0
      rw [show p x=0 from if_neg hx,ih ht,zero_add]
  exact (Nat.ne_of_gt nonzero) (hz _ hn)

/-- A late-width driver can obtain its native charged callback contract
directly from the indexed widths attached to this ledger. -/
theorem indexed (k : ℕ) (hf : 0<f k) (hk : WidthRectangleAxisBudget.cutoff≤k) :
    ∃ i<(WidthRectangleAxisBudget.widths k).length,
      (WidthRectangleAxisBudget.widths k).getD i 0=f k*(2*d k) := by
  rw [WidthRectangleAxisBudget.widths,if_pos hk]
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (mem k hf)
  exact ⟨i,hi,(List.getD_eq_getElem _ _ hi).trans he⟩

end
end AdaptiveDFT.WidthChargedCallback


