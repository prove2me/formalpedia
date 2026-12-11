-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_errata_catalog_at_cursor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:44:44.366366+00:00
-- url     : https://prove2.me/submissions/a793025c-f175-4e41-a177-725b118a0771

import Definitions.hex_f1.hex_b4.Def_DynApproxIdx_Main_NativeErrataPublishAtCursor
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_a7.hex_90.Thm_DynApproxIdx_Main_native_publish_errata_catalog_at_offset

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPublishAtCursor DynApproxIdx.Main.RangeTree.RAM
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


private theorem regs (j : ℕ) (h : j∈args) : j < 63 := by simp [args] at h;omega

theorem solution : NativeErrataPublishAtCursor.Spec := by
  constructor
  · intro back R frame input a prior xs s ready
    obtain ⟨floor,fit⟩:=ready.frameBounds
    obtain ⟨s63,s38,s39⟩:=ready.pointers
    obtain ⟨cursor,cursorFit⟩:=ready.cursor
    obtain ⟨u,restore,controls,u63,ui,uo,heapU⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=25) (rs:=args) (xs:=header a) floor fit s63 rfl (by decide)
      regs ready.values ready.argsAt
    have inputs : u.mem 59=a.arena ∧ u.mem 37=a.bank ∧ u.mem 49=a.origin ∧ u.mem 36=a.side ∧ u.mem 40=a.destination := by
      simpa [args,header] using controls
    have carry (j : ℕ) (lo : 128 ≤ j) : u.mem j=s.mem j := heapU j (fun h=>by have := regs j h;omega)
    have cursorU := (carry (frame+24) (by omega)).trans cursor
    have addr : (NativeErrataCallFrame.address 24).eval u.mem=frame+24 := by
      change u.mem 63+24=_
      rw [u63]
    have targetU : target.eval u.mem=destination a prior := by
      change u.mem 40+2*u.mem ((NativeErrataCallFrame.address 24).eval u.mem)=_
      rw [inputs.2.2.2.2,addr,cursorU]
      rfl
    have destFit : a.destination < R := ready.values a.destination (by simp [header])
    have checked : target.small R u.mem := by
      refine ⟨⟨Or.inl (by decide),inputs.2.2.2.2.symm ▸ destFit⟩,by change 2<R;omega,?_⟩
      refine ⟨⟨⟨Or.inl (by decide),u63.symm ▸ (by omega : frame<R)⟩,by change 24<R;omega⟩,?_⟩
      rw [addr,cursorU]
      exact ⟨Or.inr (by omega),cursorFit⟩
    let v:=u.put 40 (destination a prior)
    have install : BEval R (.set 40 target) u 1 v := by
      change BEval R (.set 40 target) u 1 (u.put 40 (destination a prior))
      rw [←targetU]
      exact .set checked
    have unchanged (j : ℕ) (no : j≠40) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne no]
    have vReady : Decoded frame input xs.length (destination a prior) a v :=
      ⟨(unchanged 63 (by decide)).trans u63,(unchanged 38 (by decide)).trans ((heapU 38 (by decide)).trans s38),
        (unchanged 39 (by decide)).trans ((heapU 39 (by decide)).trans s39),(unchanged 59 (by decide)).trans inputs.1,
        (unchanged 37 (by decide)).trans inputs.2.1,(unchanged 49 (by decide)).trans inputs.2.2.1,
        (unchanged 36 (by decide)).trans inputs.2.2.2.1,by simp [v,NatState.put]⟩
    have carryV (j : ℕ) (lo : 128 ≤ j) : v.mem j=s.mem j := (unchanged j (by omega)).trans (carry j lo)
    obtain ⟨d,emit,rows,posts,offset,d63,di,doo,heapD⟩:=native_publish_errata_catalog_at_offset.1 back R frame
      a.arena a.bank a.origin a.side a.domain input (destination a prior) prior xs v (ready.decode v vReady carryV)
    have code : BEval R program s ((5+1)+(14*xs.length+9)) d := .seq (.seq restore install) emit
    refine ⟨d,by simpa only [show (5+1)+(14*xs.length+9)=14*xs.length+15 by omega] using code,d63,rows,posts,offset,
      di.trans ui,doo.trans uo,?_⟩
    intro j lo no addr postings
    exact (heapD _ lo no addr postings).trans (carryV j lo)
  · refine ⟨⟨(native_save_and_restore_errata_call_frame.2.2 25 args regs).2,?_⟩,native_publish_errata_catalog_at_offset.2⟩
    dsimp [target,NativeErrataCallFrame.address,Cmd.room,Expr.need]
    decide
