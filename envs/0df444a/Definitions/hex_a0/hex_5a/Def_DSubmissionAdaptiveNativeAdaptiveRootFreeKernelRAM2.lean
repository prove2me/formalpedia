-- Prove2me | Definitions.hex_a0.hex_5a.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeKernelRAM2
-- name    : DSubmissionAdaptiveNativeAdaptiveRootFreeKernelRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:42:02.244848+00:00
-- url     : https://prove2.me/theorems/a05a4727-5865-543f-baf1-801e33323f48
-- title:
--   D module Submission.AdaptiveNative.AdaptiveRootFreeKernelRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_62.hex_89.Def_DSubmissionAdaptiveNativeWidthRuntimeLimits2
import Definitions.hex_f5.hex_4f.Def_DSubmissionAdaptiveNativePreparedPhysicalWalsh
import Definitions.hex_61.hex_fc.Def_DSubmissionAdaptiveNativeWidthRectangleAxisBudget3
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The closed repair-free Walsh native

The open step uses the same width planner, coefficient tables and callback
list for its semantic, resource and recurrence proofs.
-/

namespace AdaptiveDFT.AdaptiveRootFreeKernelRAM
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Filter
open AdaptiveRootFreeDriver (Ledger peak input output)
open AdaptiveAxisPassRAM (ChildPort)
open LinearMiddleWidthPlanRAM (m L f t W B slots groups volume arity low tail)
open WidthRectangleCacheRAM (alpha)
open WidthRectanglePlansRAM (plans)
open PreparedRectangleInvoice (price traversalWidths)
open MiddleGradeInjectionRAM (Data)
open FlatMiddleSchedulerRAM (chunks capacity RowWalsh)
open LinearMiddleTraversalSetupRAM (bits complement gauge exponent half)
noncomputable section

def ordinary (k : ℕ) :=
  AdaptivePreparedStepRAM.ordinary (WidthRectangleSetup.prepareWork k) k (tail k)
    (B k) (slots k) (groups k) (fun _ _ => WidthRectangleOrdinary.bankWork k)

def ledger : Ledger := WidthRectangleAxisBudget.ledger ordinary

theorem aux_half (k : ℕ) : half k=m k+ChargedFrameKernel.aux (L k) (alpha k) := by
  have h := LinearMiddleTraversalSetupRAM.half_size k
  unfold arity at h
  rw [WidthRectangleCacheRAM.dim] at h
  unfold ChargedFrameKernel.aux
  omega

theorem scheduled_step (prepare : Prog false Ty.w AdaptivePreparedStepRAM.Preparation)
    (h : Handler ChildPort) (k f t low tail W B S K cap prepareWork : ℕ) (hk : low+tail=k)
    (Q : PreparedFlatMiddleBatchRAM.Traversal.T) (v : Binary.Bits k → ℂ)
    (Y : ℕ → ℕ → Data) (bankWork : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (hprep : (run prepare k).OK (AdaptivePreparedStepRAM.plan tail W B (2^low) S Q) prepareWork cap)
    (hW : 0 < W) (hB : 0 < B) (hS : B ≤ S) (hN : 2^k=K*capacity W (2^low) S)
    (hcap : FlatMiddleSchedulerRAM.peak W B (2^low) S (2^k) ≤ cap)
    (hfinal : 2^k+2^low*2^tail+tail+4 ≤ cap)
    (ht : ∀ b < K, ∀ j < chunks B S, (GradeBoundaryLinkRAM.concrete.run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B)
        ((Binary.bits k).tape v))).OK (Y b j)
        (bankWork b j+price p (traversalWidths f t Q.1)) cap)
    (hY : RowWalsh low W B S K ((Binary.bits k).tape v) Y) :
    ((AdaptivePreparedStepRAM.step prepare).run h (input k v)).OK (output k v)
      (AdaptivePreparedStepRAM.ordinary prepareWork k tail B S K bankWork +
        price p (AdaptivePreparedStepRAM.visits f t B S K Q)) cap := by
  subst k
  exact AdaptivePreparedStepRAM.step_ok prepare h f t low tail W B S K cap prepareWork Q v Y
    bankWork p hprep hW hB hS hN hcap hfinal ht hY

set_option maxHeartbeats 3000000 in
/-- The actual width-specific scheduler computes Walsh on every complex input
and pays precisely the ordinary estimate plus the emitted callback tariff. -/
theorem open_ok (k cap : ℕ) (v : Binary.Bits k → ℂ) (h : Handler ChildPort) (p : ℕ → ℕ)
    (hf : 0 < f k) (hlate : WidthRectangleAxisBudget.cutoff ≤ k)
    (hLimits : WidthRuntimeLimits.Limits k cap) (hPrep : WidthRectangleSetupCap.cap k ≤ cap)
    (hChild : ∀ i < ledger.count k, ∀ x : Binary.Bits (ledger.width k i) → ℂ,
      (h ((Binary.bits (ledger.width k i)).tape x)).OK
        (output (ledger.width k i) x) (p (ledger.width k i)) cap) :
    (WidthRectangleLedger.step.run h (input k v)).OK (output k v) (ledger.charge p k) cap := by
  have use : ∀ u ∈ WidthRectangleLedger.callbacks k, RectangleCallbackLedgerRAM.AtWidth h u (p u) cap := by
    intro u hu
    obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp hu
    have hI : i < ledger.count k := by
      simpa only [ledger,WidthRectangleAxisBudget.ledger,PreparedRectangleInvoice.driverLedger,
        WidthRectangleAxisBudget.widths,if_pos hlate] using hi
    have hWidth : ledger.width k i=u := by
      simpa only [ledger,WidthRectangleAxisBudget.ledger,PreparedRectangleInvoice.driverLedger,
        WidthRectangleAxisBudget.widths,if_pos hlate,List.getD_eq_getElem _ _ hi] using hEq
    have hh : RectangleCallbackLedgerRAM.AtWidth h (ledger.width k i) (p (ledger.width k i)) cap :=
      hChild i hI
    rw [hWidth] at hh
    exact hh
  have fit := fun src dst hs hd he U hU =>
    WidthBoundaryExecution.fits k src dst cap h U p hf hs hd he (hLimits.boundary src dst) hU use
  have routed := WidthBoundarySemantics.adjacent_of_ledger k cap hf h p use
    (fun src dst _ _ _ => (WidthBoundaryExecution.capacity_free k src dst).trans (hLimits.boundary src dst)) fit
  let aux := ChargedFrameKernel.aux (L k) (alpha k)
  have hHalf : half k=m k+aux := aux_half k
  have hLow : PreparedPhysicalWalsh.width (m k) aux (f k)=low k := by
    rw [PreparedPhysicalWalsh.width,←hHalf,LinearMiddleTraversalSetupRAM.gauge_width]
  have hExponent : exponent k=(m k+aux)*f k := by
    rw [LinearMiddleTraversalSetupRAM.exponent_eq,hHalf]
  have hGauge : gauge k=MiddleGaugeTableRAM.table (m k+aux) (f k) := by
    rw [LinearMiddleTraversalSetupRAM.gauge,hHalf]
  have hB : PreparedPhysicalWalsh.R (t k)=B k := (LinearMiddleWidthPlanRAM.middle_size k).symm
  have hm := LinearMiddleWidthPlanRAM.twice_t k
  have hOdd : Odd (m k) := ⟨t k-1, by omega⟩
  let route := GradeBoundaryLinkRAM.concreteRoute h (plans k)
  let X := (Binary.bits k).tape v
  let packed (b j : ℕ) := MiddleBankPackingRAM.packed (W k) (B k) (volume k) (slots k)
    (b*capacity (W k) (volume k) (slots k)) (j*B k) X
  let Y (b j : ℕ) := PreparedPhysicalWalsh.result route (t k) (m k) aux (f k) (packed b j)
  have hRoute : PackedMiddleSemantics.Adjacent route (t k) (W k)
      (2^PreparedPhysicalWalsh.width (m k) aux (f k))
      (PackedWalshGauge.physicalQuery aux (f k) hm) := routed
  have hY : RowWalsh (low k) (W k) (B k) (slots k) (groups k) X Y := by
    rw [←hLow,←hB]
    apply PreparedPhysicalWalsh.scheduler_rows aux (f k) (slots k) (groups k) hm hOdd route hRoute
    intro b _ j _
    unfold Y packed
    rw [hB,hLow]
    rfl
  have hBank (b j : ℕ) :
      (GradeBoundaryLinkRAM.concrete.run h (plans k,LinearMiddleTraversalSetupRAM.params k,
        packed b j)).OK (Y b j)
        (WidthRectangleOrdinary.bankWork k+price p (traversalWidths (f k) (t k) (plans k))) cap := by
    have hU : (packed b j).len=W k := (MiddleBankPackingRAM.packed_rectangular ..).1
    simpa only [Y,PreparedPhysicalWalsh.result,PreparedPhysicalWalsh.input,hExponent,hGauge,route,
      LinearMiddleTraversalSetupRAM.complement,PreparedPhysicalWalsh.complement,bits]
      using WidthRectangleOrdinary.bank_ok k cap h p (packed b j) hU hLimits.bank hLimits.grade
        hLimits.exponent hLimits.crossing fit
  have hPrep' := (WidthRectanglePlansRAM.prepare_ok k).mono le_rfl hPrep
  have hPos : 0 < B k := by rw [LinearMiddleWidthPlanRAM.middle_size]; exact Nat.centralBinom_pos _
  rw [ledger,WidthRectangleAxisBudget.charge ordinary p k hlate]
  exact scheduled_step WidthRectanglePlansRAM.prepare h k (f k) (t k) (low k) (tail k) (W k) (B k)
    (slots k) (groups k) cap (WidthRectangleSetup.prepareWork k) (WidthRectangleLedger.prepared k) v
    Y (fun _ _ => WidthRectangleOrdinary.bankWork k) p (hk := LinearMiddleWidthPlanRAM.split k)
    hPrep' (Nat.two_pow_pos _) hPos (LinearMiddleWidthPlanRAM.slots_fit k).1
    (LinearMiddleWidthPlanRAM.scheduled_split k hf).1 hLimits.scheduler hLimits.final (fun b _ j _ => hBank b j) hY

def Ready (k : ℕ) : Prop :=
  0 < f k ∧ WidthRectangleAxisBudget.cutoff ≤ k ∧
    WidthRuntimeLimits.Limits k (peak WidthRuntimeLimits.degree k) ∧
    WidthRectangleSetupCap.cap k ≤ peak WidthRuntimeLimits.degree k

theorem eventually_ready : ∀ᶠ k : ℕ in atTop, Ready k := by
  filter_upwards [eventually_ge_atTop 10800, eventually_ge_atTop WidthRectangleAxisBudget.cutoff,
    WidthRuntimeLimits.eventually_limits, WidthRectangleSetupCap.eventually_cap]
    with k hk hcut hLimits hPrep
  have hf := ((LinearMiddleWidthPlanRAM.active_iff k).mp (LinearMiddleWidthPlanRAM.active_large hk)).2
  have hc : (2^k+2)^WidthRectangleSetupCap.degree ≤ peak WidthRuntimeLimits.degree k :=
    Nat.pow_le_pow_right (by positivity) (le_max_right _ _)
  exact ⟨hf,hcut,hLimits,hPrep.trans hc⟩

def cutoff : ℕ := (eventually_atTop.1 eventually_ready).choose
def degree : ℕ := max WidthRuntimeLimits.degree cutoff

theorem cutoff_ready (k : ℕ) (hk : cutoff ≤ k) : Ready k :=
  (eventually_atTop.1 eventually_ready).choose_spec k hk

def body : AdaptiveRootFreeDriver.OpenWalsh :=
  AdaptiveRootFreeDriver.guarded cutoff WidthRectangleLedger.step

def chargedLedger : Ledger := ledger.withCutoff cutoff

theorem local_step : AdaptiveRootFreeDriver.LocalStep body chargedLedger degree := by
  have hDegree : 2 ≤ degree :=
    (by decide : 2 ≤ 4).trans (WidthRuntimeLimits.degree_ge.trans (le_max_left _ _))
  have hCutoff : cutoff ≤ peak degree 0 := by
    change cutoff ≤ 3^degree
    exact (Nat.lt_two_pow_self (n := cutoff)).le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) cutoff).trans
        (Nat.pow_le_pow_right (by decide : 0 < 3) (le_max_right _ _)))
  apply AdaptiveRootFreeDriver.guarded_ok cutoff WidthRectangleLedger.step ledger degree hDegree hCutoff
  intro k hk v h p cap hCap hChild
  obtain ⟨hf,hlate,hLimits,hPrep⟩ := cutoff_ready k hk
  have hWord : peak WidthRuntimeLimits.degree k ≤ cap := by
    apply le_trans _ hCap
    unfold peak
    exact Nat.pow_le_pow_right (by positivity) (le_max_left _ _)
  refine open_ok k cap v h p hf hlate ⟨?_,hLimits.bank.trans hWord,hLimits.grade.trans hWord,
    hLimits.exponent.trans hWord,?_,hLimits.scheduler.trans hWord,hLimits.final.trans hWord⟩
    (hPrep.trans hWord) hChild
  · exact fun src dst => (hLimits.boundary src dst).trans hWord
  · exact fun r hr => (hLimits.crossing r hr).trans hWord

theorem margins : AdaptiveRootFreeDriver.Margins chargedLedger :=
  WidthRectangleAxisBudget.margins ordinary cutoff WidthRectangleSetup.ordinary

/-- A single closed program works at every width and in either verifier paint. -/
theorem can (cl : Paint) (mode : Bool) {I : Type} (k : I → ℕ) (v : ∀ i, Binary.Bits (k i) → ℂ) :
    Can mode (fun i => 2^k i) (Ty.p Ty.w (Ty.a (Ty.c cl))) (Ty.a (Ty.c cl))
      (fun i => (k i,(Binary.bits (k i)).tape (v i))) (fun i => output (k i) (v i))
      (fun i => 2^k i*AdaptiveRootFreeDriver.cellRate (k i)) :=
  AdaptivePreparedStepRAM.closed_tight_can body chargedLedger degree
    ((by decide : 1 ≤ 4).trans (WidthRuntimeLimits.degree_ge.trans (le_max_left _ _)))
    local_step margins cl mode k v

end
end AdaptiveDFT.AdaptiveRootFreeKernelRAM


