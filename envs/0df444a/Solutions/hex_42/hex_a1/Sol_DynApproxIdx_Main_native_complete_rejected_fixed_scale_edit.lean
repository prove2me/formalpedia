-- Prove2me | solution 1 for DynApproxIdx.Main.native_complete_rejected_fixed_scale_edit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:05:14.7281+00:00
-- url     : https://prove2.me/submissions/014cb4c5-b518-4ddd-bcd4-591b81e89d4e

import Definitions.hex_95.hex_ae.Def_DynApproxIdx_Main_NativeRejectedFixedScaleEdit
import Theorems.hex_65.hex_e6.Thm_DynApproxIdx_Main_native_fixed_scale_operation_dispatch
import Theorems.hex_06.hex_1b.Thm_DynApproxIdx_Main_native_install_fixed_scale_update_handlers
import Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path
import Theorems.hex_84.hex_6d.Thm_DynApproxIdx_Main_native_commit_rejected_letter_edit

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRejectedFixedScaleEdit DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFallbackEditFrame (base rootCell)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell commitCell gateTime)
open DynApproxIdx.Main.FixedScaleController (observe header directory)
open DynApproxIdx.Main.FixedScaleDispatch (Header Result overhead)
open DynApproxIdx.Main.NativeLetterIngress (Edit)
open DynApproxIdx.Main.NativeRawBasePublish (changed)
set_option maxHeartbeats 1500000

private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

private theorem firstComplete {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (t : ℕ)
    (done : IsCompleted P (run P η s t)) (earlier : ∀j<t,¬IsCompleted P (run P η s j)) :
    complete P η s=some (run P η s t) ∧ time P η s=(t : ℕ∞) := by
  classical
  have reached : ∃n,IsCompleted P (run P η s n) := ⟨t,done⟩
  have eq : Nat.find reached=t := le_antisymm (Nat.find_min' reached done)
    (Nat.le_of_not_gt (fun h=>earlier _ h (Nat.find_spec reached)))
  refine ⟨?_,?_⟩
  · simp [complete,reached,eq]
  · unfold time
    refine le_antisymm (iInf_le_of_le t (iInf_le_of_le done le_rfl)) (le_iInf (fun j=>le_iInf (fun h=>?_)))
    exact ENat.natCast_le_natCast.mpr (Nat.le_of_not_gt (fun h0=>earlier _ h0 h))

private theorem peakJoin {w : ℕ} {a b d : Config w} {X Y : ℕ}
    (first : usedCells b≤usedCells a+(X : ℕ)) (later : usedCells d≤usedCells b+(Y : ℕ)) :
    usedCells d≤usedCells a+(X+Y : ℕ) := by
  calc
    usedCells d ≤ usedCells b+(Y : ℕ) := later
    _ ≤ (usedCells a+(X : ℕ))+(Y : ℕ) := add_le_add_left first _
    _ = usedCells a+(X+Y : ℕ) := by rw [ENat.natCast_add,add_assoc]

theorem solution : NativeRejectedFixedScaleEdit.Spec := by
  intro σ w prob arena B top a b tmp wb mid row rb root i k count t L e old T goodEdit goodQuery η c P next entered ready
  let ret:=FixedScaleDispatch.commitPc next
  let atEdit:=FixedScaleDispatch.endPc next
  let atReject:=NativeInstallUpdateHandlers.rejectedEntry atEdit goodEdit
  let U:=NativeInstallUpdateHandlers.updates ret goodEdit
  let Q:=fun hard=>NativeFixedScaleResidualHandler.handler base hard ret goodQuery
  obtain ⟨gateCode,editCode⟩:=native_install_fixed_scale_update_handlers prob arena goodEdit goodQuery
  obtain ⟨f,fb,decoded,earlyF,peakF⟩:=(native_fixed_scale_operation_dispatch prob arena U Q).2.2.1
    σ w k count T [] (e.operation i) ready.domain η c entered (by simpa using ready.supplied) ready.current
  let u:=run P η c f
  change Result next atEdit (atEdit+(U atEdit).length) (e.operation i) k count T [] c u at decoded
  have fb' : f≤overhead := by cases e <;> simpa [Edit.operation,FixedScaleDispatch.charge] using fb
  obtain ⟨tagAt,_,_,decoded⟩:=decoded
  have inputs : u.pc=atEdit ∧ (u.mem 45).toNat=i ∧ e.rawInput (observe u) ∧ u.input=[] ∧
      u.output=c.output ∧ ∀j,128 ≤ j → u.mem j=c.mem j := by
    cases e with
    | insertion a => exact decoded
    | deletion =>
      obtain ⟨pc,pos,data,out,heap⟩:=decoded
      exact ⟨pc,pos,trivial,data,out,heap⟩
  obtain ⟨editPc,pos,letter,data,out,heap⟩:=inputs
  have kind : (u.mem 4).toNat=e.tag := by cases e <;> exact tagAt
  have flagU : (observe u).mem flagCell=1 := (congrArg BitVec.toNat (heap _ (by decide))).trans ready.rejected
  obtain ⟨g,gb,gate,gateInput,gateOutput,gateHeap,gateEarly,gatePeak⟩:=native_select_rejected_query_path
    σ w flagCell atEdit atReject true P η u (observe u) (by decide) (by change 140<cap σ;have := ready.memory;omega)
    ready.width.2.1 ready.width.2.2 editPc gateCode ⟨fun _ _=>rfl,rfl,rfl⟩ flagU
  let v:=run P η u g
  have high (j : ℕ) (lo : 128 ≤ j) : v.mem j=c.mem j :=
    (gateHeap j (Or.inr lo) (by omega) (by omega)).trans (heap j lo)
  have readTag : (observe v).mem 4=e.tag := (congrArg BitVec.toNat (gateHeap 4 (Or.inl (by decide)) (by decide) (by decide))).trans kind
  have readPos : (observe v).mem 45=i := (congrArg BitVec.toNat (gateHeap 45 (Or.inl (by decide)) (by decide) (by decide))).trans pos
  have readLetter : e.rawInput (observe v) := by
    cases e with
    | deletion => trivial
    | insertion a => exact (congrArg BitVec.toNat (gateHeap 46 (Or.inl (by decide)) (by decide) (by decide))).trans letter
  have vData : (observe v).input=[] := gateInput.trans data
  have localReady := ready.body (observe v) vData readTag readPos readLetter (fun _ lo=>congrArg BitVec.toNat (high _ lo))
  have vCount : (observe v).mem commitCell=count :=
    (congrArg BitVec.toNat (high _ (by decide))).trans ready.current.2.2
  obtain ⟨h,endAt,id,L',hb,allocation,leftSpace,extension,size,finish,_,elapsed,empty,output,countNow,rejected,image,cfg,finalHeap,peakH⟩:=
    native_commit_rejected_letter_edit σ w B top a b tmp wb mid row rb root i count t L e old T (observe v)
      localReady vData vCount ready.domain.count ready.width.1 P η atReject ret next v gate editCode ⟨fun _ _=>rfl,rfl,rfl⟩
  let total:=f+(g+h)
  let d:=run P η v h
  have executed : run P η c total=d := by unfold total d;rw [consecutive,consecutive]
  have done : IsCompleted P (run P η c total) := by rw [executed];exact ⟨⟨0,by rw [finish];exact editCode.next⟩,empty⟩
  have earliest (j : ℕ) (lt : j<total) : ¬IsCompleted P (run P η c j) := by
    by_cases inFront : j < f
    · exact earlyF _ inFront
    · by_cases inGate : j < f+g
      · rw [show j=f+(j-f) by omega,consecutive]
        exact gateEarly _ (by omega)
      · rw [show j=f+(g+(j-(f+g))) by omega,consecutive,consecutive]
        intro tooSoon
        have speed : time P η v≤(j-(f+g) : ℕ) := by
          unfold time
          exact iInf_le_of_le _ (iInf_le_of_le tooSoon le_rfl)
        rw [elapsed] at speed
        have le := ENat.natCast_le_natCast.mp speed
        dsimp [total] at lt
        omega
  obtain ⟨completed,actualTime⟩:=firstComplete P η c total done earliest
  obtain ⟨floor,wFloor,mFloor,eFloor,rFloor,rFit⟩:=localReady.shape
  have preserved (j : ℕ) (lo : 128 ≤ j) (no : j≠commitCell) (away : ¬NativeRunRejectedEdit.writes wb rb mid row top endAt id j) :
      d.mem j=c.mem j := (finalHeap j lo no away).trans (high j lo)
  have threshold : (d.mem header).toNat=k := by
    rw [preserved _ (by decide) (by decide)]
    · exact ready.current.1
    · simp [NativeRunRejectedEdit.writes,changed,header,directory,base,rootCell]
      omega
  have totalBound : total≤budget t old e i id := by
    change g≤gateTime at gb
    unfold budget total
    omega
  refine ⟨total,endAt,id,L',totalBound,allocation,leftSpace,extension,size,executed ▸ finish,completed,actualTime,executed ▸ empty,
    ?_,?_,executed ▸ rejected,executed ▸ image,executed ▸ cfg,?_,?_⟩
  · rw [executed,output,gateOutput,out]
  · rw [executed]
    exact ⟨threshold,image.2.1,countNow⟩
  · rw [executed]
    exact preserved
  · intro l le
    by_cases inFront : l≤f
    · obtain ⟨coin,peak⟩:=peakF l inFront
      exact ⟨coin,peak.trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by unfold budget;omega)) _)⟩
    · by_cases inGate : l≤f+g
      · rw [show l=f+(l-f) by omega,consecutive]
        obtain ⟨coin,peak⟩:=gatePeak (l-f) (by omega)
        obtain ⟨coinU,spaceU⟩:=peakF f le_rfl
        refine ⟨coin.trans coinU,(peakJoin spaceU peak).trans ?_⟩
        exact add_le_add_right (ENat.natCast_le_natCast.mpr (by unfold budget gateTime;omega)) _
      · rw [show l=f+(g+(l-(f+g))) by omega,consecutive,consecutive]
        obtain ⟨coin,space⟩:=peakH (l-(f+g)) (by dsimp [total] at le;omega)
        obtain ⟨coinU,spaceU⟩:=peakF f le_rfl
        obtain ⟨coinV,spaceV⟩:=gatePeak g le_rfl
        exact ⟨coin.trans (coinV.trans coinU),peakJoin (peakJoin spaceU spaceV) space⟩
