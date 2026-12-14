-- Prove2me | Definitions.hex_8a.hex_af.Def_DSubmissionAdaptiveNativeWidthBoundaryExecution2
-- name    : DSubmissionAdaptiveNativeWidthBoundaryExecution2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:33:27.113628+00:00
-- url     : https://prove2.me/theorems/8aafbfc9-56c2-5157-990b-ba21e8b053f7
-- title:
--   D module Submission.AdaptiveNative.WidthBoundaryExecution
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b3.hex_6a.Def_DSubmissionAdaptiveNativeWidthBoundarySemantics2
import Definitions.hex_d8.hex_e3.Def_DSubmissionAdaptiveNativeWidthChargedExecution2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Runtime contracts for the generated boundary table -/

namespace AdaptiveDFT.WidthBoundaryExecution
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort)
open RectangleCallbackLedgerRAM (AtWidth)
open MiddleGradeInjectionRAM (Data Rectangular)
open PreparedBoundaryAssemblyRAM (Fragment)
open PreparedGradeBoundaryRAM (Rect)
open LinearMiddleWidthPlanRAM (m L f t W volume)
open WidthRectangleCacheRAM (alpha colorBits)
open WidthRectanglePlansRAM (plans size adjacent)
open LinearMiddleTraversalSetupRAM (bits rankTable)
open WidthRectangleOrdinary (fragments line)
open PreparedRectangleInvoice (pieceWidths childItem)
open GradeBoundaryLinkRAM (PlanFits planAt)
noncomputable section

def capacity (k src dst : ℕ) : ℕ :=
  let P := fragments k src dst
  FreeGradeKernelRAM.capRequired (L k) (alpha k) (colorBits k) (m k) (f k) (size k src) (size k dst) +
    P.len+(PreparedBoundaryAssemblyRAM.records P).len+2*W k+volume k+size k src+2*size k dst+10

theorem capacity_free (k src dst : ℕ) :
    FreeGradeKernelRAM.capRequired (L k) (alpha k) (colorBits k) (m k) (f k) (size k src) (size k dst) ≤
      capacity k src dst := by dsimp only [capacity]; omega

theorem rank_bound (k src dst j i : ℕ) (hj : j < bits k) (hi : i < size k dst) :
    ((rankTable (bits k) src dst).look j (Tape.empty ℕ)).look i 0 ≤ size k src := by
  rw [LinearMiddleTraversalSetupRAM.rank_query k src dst j hj,QueryGradeDirectoryRAM.ranks,
    Tape.look_tab,if_pos (show i < (SparseMiddleGradesRAM.grade (bits k) dst).len by
      rw [SparseMiddleGradesRAM.grade_len]; exact hi)]
  unfold size
  rw [←SparseMiddleGradesRAM.grade_len]
  exact SparseMiddleRoutingRAM.directory_le ..

theorem free_bill (k src dst cap : ℕ) (h : Handler ChildPort) (U : Data) (p : ℕ → ℕ)
    (hf : 0 < f k) (hs : src≤t k) (hd : dst≤t k) (he : adjacent src dst)
    (hc : capacity k src dst≤cap) (hU : Rectangular (W k) (size k src) (volume k) U)
    (hUse : ∀ u ∈ WidthRectangleLedger.callbacks k, AtWidth h u (p u) cap)
    (a : Fin (LinearFreeDescriptorsRAM.oddCount (L k)))
    (i : Fin (FreePlanBankRAM.rowCount (L k) (colorBits k) (2*a.val+1))) :
    FreeGradeKernelRAM.billed h U (f k) cap p
      (EmittedGradeBankRAM.freeFragment (WidthRectangleCacheRAM.free k) (size k src) (size k dst)
        (rankTable (bits k) src dst) a.val i.val).1 := by
  rw [←WidthBoundarySemantics.free_eq k]
  have hr : 0 < size k dst := Nat.choose_pos (by unfold bits; omega)
  have hM : m k<bits k := by unfold bits; rw [LinearMiddleWidthPlanRAM.twice_t]; omega
  apply FreeGradeKernelRAM.bill (WidthRectangleCacheRAM.alpha_even k) (WidthRectangleCacheRAM.alphabet k)
    h _ _ cap _ U p hf hr ((capacity_free k src dst).trans hc)
  · rwa [WidthRectangleCacheRAM.labels k,WidthBoundarySemantics.volume_eq k]
  · intro j hj r hr'
    exact rank_bound k src dst j r (hj.trans hM) hr'
  · intro u v w hw
    exact hUse w (WidthFreeCallbacks.numbered k src dst hs hd he u v w hw)

theorem fits (k src dst cap : ℕ) (h : Handler ChildPort) (U : Data) (p : ℕ → ℕ)
    (hf : 0 < f k) (hs : src≤t k) (hd : dst≤t k) (he : adjacent src dst)
    (hc : capacity k src dst≤cap) (hU : Rectangular (W k) (size k src) (volume k) U)
    (hUse : ∀ u ∈ WidthRectangleLedger.callbacks k, AtWidth h u (p u) cap) :
    PlanFits h (planAt (plans k) src dst) U (size k src) (size k dst) (W k) (volume k) cap
      (line k src dst U) (childItem (f k) p (plans k) src dst U) := by
  let P := fragments k src dst
  let R := rankTable (bits k) src dst
  let id := R.look (m k) (Tape.empty _)
  let F := WidthRectangleCacheRAM.free k
  let S := ChargedPlanFragmentsRAM.output (L k) (alpha k) (m k) (f k) (size k dst) (volume k)
    (WidthRectangleCacheRAM.alpha_even k) R
  let T := FreePlanFragmentsRAM.output F (size k src) (size k dst) R
  have hM : m k<bits k := by unfold bits; rw [LinearMiddleWidthPlanRAM.twice_t]; omega
  have hId : id.len=size k dst := PackedBoundaryReadout.rank_len (bits k) src dst (m k) hM
  have hP : planAt (plans k) src dst=PreparedBoundaryAssemblyRAM.output (W k) (size k dst) (volume k) id P := by
    rw [GradeBoundaryLinkRAM.planAt,WidthRectanglePlansRAM.plan_read k src dst (by omega) (by omega),
      WidthRectanglePlansRAM.planAt,if_pos he]
    rfl
  have hCount := WidthRectangleOrdinary.directory_size k src dst
  change RectangleBankAccumulationRAM.incidenceCount
    (RectangleIncidenceDirectoryRAM.image (W k) (PreparedBoundaryAssemblyRAM.records P)) =
      (PreparedBoundaryAssemblyRAM.records P).len at hCount
  have hc' : _+P.len+(PreparedBoundaryAssemblyRAM.records P).len+2*W k+volume k+size k src+2*size k dst+10≤cap := hc
  rw [hP]
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · change P.len≤cap
    omega
  · intro i hi
    change i < id.len at hi
    rw [hId] at hi
    exact rank_bound k src dst (m k) i hM hi
  · change id.len+U.len+size k src+volume k+4≤cap
    rw [hU.1,hId]
    omega
  · change size k dst+volume k+W k+RectangleBankAccumulationRAM.incidenceCount
      (RectangleIncidenceDirectoryRAM.image (W k) (PreparedBoundaryAssemblyRAM.records P))+4≤cap
    rw [hCount]
    omega
  · intro i hi
    let G := (P.look i Fragment.blank).1
    have hi' : i<P.len := hi
    have hRead : (PreparedBoundaryAssemblyRAM.pieces P).look i Rect.blank=G := by
      rw [PreparedBoundaryAssemblyRAM.pieces,Tape.look_tab,if_pos hi']
    have hLine : line k src dst U i = WidthRectangleOrdinary.item G := by
      unfold line
      rw [hP]
      exact congrArg WidthRectangleOrdinary.item hRead
    have hChild : childItem (f k) p (plans k) src dst U i = PreparedRectangleInvoice.price p (pieceWidths (f k) G) := by
      unfold childItem
      rw [hP]
      exact congrArg (fun z => PreparedRectangleInvoice.price p (pieceWidths (f k) z)) hRead
    rw [hLine,hChild]
    change let b := PreparedGradeBoundaryRAM.rectangle.run h ((PreparedBoundaryAssemblyRAM.pieces P).look i Rect.blank,U)
           b.OK b.val _ _
    rw [hRead]
    change FreeGradeKernelRAM.billed h U (f k) cap p G
    by_cases hs' : i<S.len
    · have hPeek : P.look i Fragment.blank=S.look i Fragment.blank := TapeConcatRAM.appended_left Fragment.blank S T i hs'
      let A := ChargedPlanFragmentsRAM.emitted (L k) (alpha k) (m k) (f k) (size k dst) (volume k)
        (WidthRectangleCacheRAM.alpha_even k) R
      obtain ⟨s,hs₁,j,hj,heq⟩ := TapeConcatRAM.prefix_index Fragment.blank A hs'
      have val := TapeConcatRAM.prefix_read Fragment.blank A hs₁ hj
      change S.look ((TapeConcatRAM.prefixTape Fragment.blank A s).len+j) Fragment.blank = _ at val
      have hs₂ : s < L k/2+1 := hs₁
      have hA : A.look s (Tape.empty _)=Tape.tab (LinearChargedDescriptorsRAM.total (alpha k+2) (L k) s)
          (fun j => EmittedGradeBankRAM.chargedFragment (L k) (alpha k) (m k) (f k) (size k dst) (volume k)
            s j (WidthRectangleCacheRAM.alpha_even k) R) := by
        change (Tape.tab (L k/2+1) _).look s _=_
        rw [Tape.look_tab,if_pos hs₂]
        rfl
      rw [hA] at hj val
      change j < LinearChargedDescriptorsRAM.total (alpha k+2) (L k) s at hj
      rw [Tape.look_tab,if_pos hj] at val
      have hG : G=(EmittedGradeBankRAM.chargedFragment (L k) (alpha k) (m k) (f k) (size k dst) (volume k)
        s j (WidthRectangleCacheRAM.alpha_even k) R).1 := congrArg Prod.fst (hPeek.trans
          ((congrArg (fun n => S.look n Fragment.blank) heq).trans val))
      rw [hG]
      exact WidthChargedExecution.emitted k src dst s j cap h p U hf ((capacity_free k src dst).trans hc) hUse
    · let j := i-S.len
      have ht' : j<T.len := by change i<S.len+T.len at hi'; unfold j; omega
      have hPeek := TapeConcatRAM.appended_right Fragment.blank S T j ht'
      rw [show S.len+j=i by unfold j; omega] at hPeek
      let A := FreePlanFragmentsRAM.emitted F (size k src) (size k dst) R
      obtain ⟨u,hu,v,hv,heq⟩ := TapeConcatRAM.prefix_index Fragment.blank A ht'
      have val := TapeConcatRAM.prefix_read Fragment.blank A hu hv
      change T.look ((TapeConcatRAM.prefixTape Fragment.blank A u).len+v) Fragment.blank = _ at val
      have hu₁ : u < F.len := hu
      have hA : A.look u (Tape.empty _)=Tape.tab (FreePlanFragmentsRAM.atLayer F u).len
          (fun j => EmittedGradeBankRAM.freeFragment F (size k src) (size k dst) R u j) := by
        change (Tape.tab F.len _).look u _=_
        rw [Tape.look_tab,if_pos hu₁]
        rfl
      rw [hA] at val hv
      change v < (FreePlanFragmentsRAM.atLayer F u).len at hv
      rw [Tape.look_tab,if_pos hv] at val
      have hG : G=(EmittedGradeBankRAM.freeFragment F (size k src) (size k dst) R u v).1 := congrArg Prod.fst
        (hPeek.trans ((congrArg (fun n => T.look n Fragment.blank) heq).trans val))
      rw [hG]
      have hu₂ : u < LinearFreeDescriptorsRAM.oddCount (L k) := hu₁
      let s : Fin (LinearFreeDescriptorsRAM.oddCount (L k)) := ⟨u,hu₂⟩
      have hv' : v < FreePlanBankRAM.rowCount (L k) (colorBits k) (2*u+1) := by
        simpa only [F,WidthRectangleCacheRAM.free,FreePlanBankRAM.bank,FreePlanFragmentsRAM.atLayer,
          Tape.look_tab,if_pos hu₂,Tape.len_tab] using hv
      exact free_bill k src dst cap h U p hf hs hd he hc hU hUse s ⟨v,hv'⟩

end
end AdaptiveDFT.WidthBoundaryExecution


