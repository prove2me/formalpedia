-- Prove2me | solution 1 for DynApproxIdx.Main.native_start_errata_walk_from_header
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:50:16.286784+00:00
-- url     : https://prove2.me/submissions/7fdc16d1-5d29-4975-a68f-88fbb5eba8f5

import Definitions.hex_bb.hex_ad.Def_DynApproxIdx_Main_NativeErrataWalkFromHeader
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_f1.hex_92.Thm_DynApproxIdx_Main_native_walk_errata_catalog_handles_with_routing_fields

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataWalkFromHeader DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · exact preserve


open DynApproxIdx.Main.NativeErrataCatalogVisit (cursorRegisters layout)

private theorem small (r : ℕ) (hit : r∈cursorRegisters) : r < 63 := by
  simp [cursorRegisters] at hit
  omega

theorem solution : NativeErrataWalkFromHeader.Spec := by
  constructor
  · intro R frame offset table start bank queue bs ids log sub pivot subCost pivotCost I s ready
    obtain ⟨floor,fit⟩:=ready.limits
    obtain ⟨u,restore,controls,frameU,ui,uo,heapU⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=offset) (rs:=cursorRegisters) (xs:=header table start bank queue log.length)
      floor fit ready.frameReg rfl (by decide) small ready.values ready.configuration
    have initial : layout frame queue table start bank 0 log.length u := by
      simpa [layout,cursorRegisters,header,frameU] using controls
    obtain ⟨a,d,ab,walk,last,valid,di,doo⟩:=native_walk_errata_catalog_handles_with_routing_fields.1
      R frame table start bank queue bs ids log sub pivot subCost pivotCost I u
      (ready.step u initial (fun j lo=>heapU j (fun h=>by have := small j h;omega)))
    exact ⟨6+a,d,by omega,.seq restore walk,last,valid,di.trans ui,doo.trans uo⟩
  · intro offset sub pivot subRoom pivotRoom
    exact ⟨(native_save_and_restore_errata_call_frame.2.2 offset cursorRegisters small).2,
      native_walk_errata_catalog_handles_with_routing_fields.2 sub pivot subRoom pivotRoom⟩
