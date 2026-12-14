-- Prove2me | Definitions.hex_b3.hex_6a.Def_DSubmissionAdaptiveNativeWidthBoundarySemantics2
-- name    : DSubmissionAdaptiveNativeWidthBoundarySemantics2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:30:11.604297+00:00
-- url     : https://prove2.me/theorems/b36a0d59-4736-5318-9f12-29648bb18f43
-- title:
--   D module Submission.AdaptiveNative.WidthBoundarySemantics
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a6.hex_25.Def_DSubmissionAdaptiveNativeFreeGradeKernelRAM2
import Definitions.hex_14.hex_ec.Def_DSubmissionAdaptiveNativeWidthChargedCallback2
import Definitions.hex_17.hex_ce.Def_DSubmissionAdaptiveNativeWidthFreeCallbacks2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The compiled plan table supplies the middle traversal's grade operator -/

namespace AdaptiveDFT.WidthBoundarySemantics
open OAI.PowerSaving OAI.PowerSaving.RAM Finset
open AdaptiveAxisPassRAM (ChildPort)
open RectangleCallbackLedgerRAM (AtWidth)
open MiddleGradeInjectionRAM (Data Rectangular)
open ChargedGradeKernelRAM (V address)
open LinearMiddleWidthPlanRAM (m L d f t W volume)
open WidthRectangleCacheRAM (alpha colorBits)
open WidthRectanglePlansRAM (plans size)
open LinearMiddleTraversalSetupRAM (bits rankTable)
open CompiledBoundaryKernelRAM (freeBank)
open EmittedGradeBankRAM (freeFragment)
open PreparedRectangleInvoice (pieceWidths childItem)
open GradeBoundaryLinkRAM (PlanFits planAt concreteRoute)
noncomputable section

theorem volume_eq (k : ℕ) : V (L k) (alpha k) (m k) (f k)=volume k :=
  (ChargedGradeKernelRAM.volume ..).trans (WidthRectangleLedger.physical_volume k)

theorem free_eq (k : ℕ) :
    freeBank (L k) (alpha k) (colorBits k) (m k) (f k)=WidthRectangleCacheRAM.free k := by
  unfold freeBank WidthRectangleCacheRAM.free WidthRectangleCacheRAM.norm LinearFreeCoverPencil.normalization
  rw [WidthRectangleCacheRAM.dim,volume_eq]

theorem route_image {k src dst cap : ℕ} (h : Handler ChildPort) (p : ℕ → ℕ) (U : Data)
    (hf : PlanFits h (planAt (plans k) src dst) U (size k src) (size k dst) (W k) (volume k) cap
      (WidthRectangleOrdinary.line k src dst U) (childItem (f k) p (plans k) src dst U)) :
    let P := planAt (plans k) src dst
    (concreteRoute h (plans k) ((src,dst),U)).val =
      PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 U := by
  intro P
  have hh := PreparedGradeBoundaryRAM.execute_bound_ok h P.1.1 P.1.2 (size k src) cap P.2.1 P.2.2.1
    P.2.2.2 U _ _ hf.list hf.ranks hf.ingress hf.output hf.rectangles
  unfold concreteRoute GradeBoundaryLinkRAM.route
  rw [GradeBoundaryLinkRAM.dispatch_bill]
  exact hh.result

/-- For every directed adjacent pair, the actual executor's output is the
paired query on the occupied grade rows. The invoicing assumptions are the
same contracts needed to run the executor on arbitrary inputs. -/
theorem adjacent (k cap : ℕ) (hf : 0 < f k) (h : Handler ChildPort) (p : ℕ → ℕ)
    (hc : AtWidth h (f k*(2*d k)) (p (f k*(2*d k))) cap)
    (hCap : ∀ src dst, src≤t k → dst≤t k → src+1=dst ∨ dst+1=src →
      FreeGradeKernelRAM.capRequired (L k) (alpha k) (colorBits k) (m k) (f k) (size k src) (size k dst)≤cap)
    (hFree : ∀ src dst, src≤t k → dst≤t k → src+1=dst ∨ dst+1=src →
      ∀ (u : Fin (LinearFreeDescriptorsRAM.oddCount (L k)))
        (i : Fin (FreePlanBankRAM.rowCount (L k) (colorBits k) (2*u.val+1))),
        ∀ w ∈ pieceWidths (f k)
          (freeFragment (WidthRectangleCacheRAM.free k) (size k src) (size k dst) (rankTable (bits k) src dst)
            u.val i.val).1, AtWidth h w (p w) cap)
    (hFit : ∀ src dst, src≤t k → dst≤t k → src+1=dst ∨ dst+1=src →
      ∀ U : Data, Rectangular (W k) (size k src) (volume k) U →
        PlanFits h (planAt (plans k) src dst) U (size k src) (size k dst) (W k) (volume k) cap
          (WidthRectangleOrdinary.line k src dst U) (childItem (f k) p (plans k) src dst U)) :
    PackedMiddleSemantics.Adjacent (concreteRoute h (plans k)) (t k) (W k)
      (V (L k) (alpha k) (m k) (f k))
      (PackedWalshGauge.physicalQuery (ChargedFrameKernel.aux (L k) (alpha k)) (f k)
        (LinearMiddleWidthPlanRAM.twice_t k)) := by
  let M := m k
  let L₀ := L k
  let a := alpha k
  let f₀ := f k
  let V₀ := V L₀ a M f₀
  let hEven := WidthRectangleCacheRAM.alpha_even k
  let hm := LinearMiddleWidthPlanRAM.twice_t k
  have hdc : d k=L₀*a+2 := WidthRectangleCacheRAM.dim k
  have hv : V₀=volume k := volume_eq k
  have hW : (a+2)^L₀=W k := WidthRectangleCacheRAM.labels k
  apply PackedMiddleSemantics.adjacent_from_ranked
  intro r hr src dst edge U hU
  have hs : src≤t k := by rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hd : dst≤t k := by rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have he : src+1=dst ∨ dst+1=src := by rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have hInput : Rectangular (W k) (size k src) (volume k) U := hv ▸ hU
  have hfit := hFit src dst hs hd he U hInput
  have hRoute := (GradeBoundaryLinkRAM.concrete_dispatch_ok h (plans k) src dst (size k src) (size k dst)
    (W k) (volume k) cap U _ _ hfit).2
  rw [←volume_eq k] at hRoute
  refine ⟨hRoute,?_⟩
  intro l hl i hi
  funext z
  let R := rankTable (bits k) src dst
  let F := freeBank L₀ a (colorBits k) M f₀
  let P := GradeBoundaryPlanRAM.fragments L₀ a M f₀ (size k src) (size k dst) V₀ hEven R F
  have hP : planAt (plans k) src dst=PreparedBoundaryAssemblyRAM.output (W k) (size k dst) V₀
      (R.look M (Tape.empty _)) P := by
    rw [GradeBoundaryLinkRAM.planAt,WidthRectanglePlansRAM.plan_read k src dst (by omega) (by omega),
      WidthRectanglePlansRAM.planAt,if_pos (show WidthRectanglePlansRAM.adjacent src dst from he)]
    unfold P GradeBoundaryPlanRAM.output
    rw [hv]
    unfold F L₀ a M f₀
    rw [free_eq k]
  have hRun := route_image h p U hfit
  dsimp only at hRun
  rw [hP] at hRun
  let H := PackedWalshGauge.physicalQuery (ChargedFrameKernel.aux L₀ a) f₀ hm
  let LID : ChargedGradeKernelRAM.Labels L₀ a := ⟨l,hW.symm ▸ hl⟩
  let rID : Fin ((2*t k).choose dst) := ⟨i,hi⟩
  let y := (address L₀ a M f₀).symm z
  have hyr : address L₀ a M f₀ y=z := (address L₀ a M f₀).apply_symm_apply z
  have hh := FreeGradeKernelRAM.ranked_image hEven (WidthRectangleCacheRAM.alphabet k) hm
    (WidthRectangleCacheRAM.queries_pos k) hf h cap src dst p (hdc ▸ hc) (hCap src dst hs hd he) U
    (hW.symm ▸ hU) (by rw [free_eq k]; exact hFree src dst hs hd he) LID rID y
  dsimp only at hh
  rw [hyr] at hh
  change RectangleBankAccumulationRAM.cell (concreteRoute h (plans k) ((src,dst),U)).val l i z.val
      = PackedMiddleSemantics.rankedRow H src dst U l i z
  rw [hRun,←hW]
  exact hh

/-- All transform assumptions are drawn from the callback list emitted
by the prepared schedule. -/
theorem adjacent_of_ledger (k cap : ℕ) (hf : 0 < f k) (h : Handler ChildPort) (p : ℕ → ℕ)
    (hUse : ∀ u ∈ WidthRectangleLedger.callbacks k, AtWidth h u (p u) cap)
    (hCap : ∀ src dst, src≤t k → dst≤t k → src+1=dst ∨ dst+1=src →
      FreeGradeKernelRAM.capRequired (L k) (alpha k) (colorBits k) (m k) (f k) (size k src) (size k dst)≤cap)
    (hFit : ∀ src dst, src≤t k → dst≤t k → src+1=dst ∨ dst+1=src →
      ∀ U : Data, Rectangular (W k) (size k src) (volume k) U →
        PlanFits h (planAt (plans k) src dst) U (size k src) (size k dst) (W k) (volume k) cap
          (WidthRectangleOrdinary.line k src dst U) (childItem (f k) p (plans k) src dst U)) :
    PackedMiddleSemantics.Adjacent (concreteRoute h (plans k)) (t k) (W k)
      (V (L k) (alpha k) (m k) (f k))
      (PackedWalshGauge.physicalQuery (ChargedFrameKernel.aux (L k) (alpha k)) (f k)
        (LinearMiddleWidthPlanRAM.twice_t k)) := by
  apply adjacent k cap hf h p (hUse _ (WidthChargedCallback.mem k hf)) hCap _ hFit
  intro src dst hs hd he u i w hw
  rw [←free_eq k] at hw
  exact hUse w (WidthFreeCallbacks.numbered k src dst hs hd he u i w hw)

end
end AdaptiveDFT.WidthBoundarySemantics


